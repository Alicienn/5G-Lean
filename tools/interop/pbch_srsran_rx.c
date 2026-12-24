/*
 * Independent receiver for the SS/PBCH blocks built by the Lean model (scenario E2E-PBCH of
 * docs/E2E_PLAN.md). It reads the blocks written by tools/interop/pbch_blocks.lean, finds the
 * block index from the reference signals, estimates the channel and decodes the PBCH with
 * srsRAN 4G (https://github.com/srsran/srsRAN_4G, AGPL-3.0, commit 9d2aac7). No srsRAN code is
 * copied here: this file only calls its interface, and is run by hand, not in CI.
 *
 *   lake env lean tools/interop/pbch_blocks.lean              # writes build/pbch_blocks.txt
 *   cmake -S srsRAN_4G -B srs -DENABLE_WERROR=OFF && make -C srs -j4 srsran_phy
 *   gcc -O2 -mavx2 -mfma -IsrsRAN_4G/lib/include -Isrs/lib/include tools/interop/pbch_srsran_rx.c \
 *       -o pbch_rx srs/lib/src/phy/libsrsran_phy.a \
 *       $(find srs/lib -name libsrsran_common.a -o -name libsrslog.a -o -name libsupport.a) \
 *       -lfftw3f -lm -lpthread -lstdc++
 *   ./pbch_rx build/pbch_blocks.txt
 */
#include <complex.h>
#include <stdio.h>
#include <string.h>
#include "srsran/phy/ch_estimation/dmrs_pbch.h"
#include "srsran/phy/phch/pbch_nr.h"

int main(int argc, char** argv)
{
  FILE* f = fopen(argv[1], "r");
  srsran_pbch_nr_t      q    = {};
  srsran_pbch_nr_args_t args = {};
  args.enable_decode         = true;
  if (srsran_pbch_nr_init(&q, &args) < 0) {
    return 2;
  }
  int      total = 0, good = 0;
  unsigned lmax, issb, cell, sfn, hrf, kmsb;
  char     bits[32];
  while (fscanf(f, "%u %u %u %u %u %u %24s", &lmax, &issb, &cell, &sfn, &hrf, &kmsb, bits) == 7) {
    static __attribute__((aligned(64))) cf_t grid[SRSRAN_SSB_NOF_RE], ce[SRSRAN_SSB_NOF_RE];
    /* an unknown flat channel: gain 0.7, rotated */
    float complex h = 0.7f * (0.6f + 0.8f * I);
    for (int i = 0; i < SRSRAN_SSB_NOF_RE; i++) {
      int re, im;
      if (fscanf(f, "%d %d", &re, &im) != 2) {
        return 3;
      }
      grid[i] = h * ((float)re + (float)im * I) * (float)M_SQRT1_2;
    }
    /* find the block index from the reference signals */
    float    best = -1.0f;
    unsigned ibar = 0;
    for (unsigned i = 0; i < 8; i++) {
      srsran_dmrs_pbch_cfg_t c = {};
      c.N_id                   = cell;
      c.L_max                  = 8;
      c.ssb_idx                = i;
      c.scs                    = srsran_subcarrier_spacing_30kHz;
      srsran_dmrs_pbch_meas_t m = {};
      if (srsran_dmrs_pbch_measure(&c, grid, &m) < 0) {
        return 4;
      }
      if (m.corr > best) {
        best = m.corr;
        ibar = i;
      }
    }
    unsigned             idx  = (lmax == 4) ? ibar % 4 : ibar;
    unsigned             n_hf = (lmax == 4) ? ibar / 4 : 0;
    srsran_dmrs_pbch_cfg_t d  = {};
    d.N_id                    = cell;
    d.L_max                   = lmax;
    d.ssb_idx                 = idx;
    d.n_hf                    = n_hf;
    d.scs                     = srsran_subcarrier_spacing_30kHz;
    if (srsran_dmrs_pbch_estimate(&d, grid, ce) < 0) {
      return 5;
    }
    srsran_pbch_nr_cfg_t cfg = {};
    cfg.N_id                 = cell;
    cfg.ssb_idx              = idx;
    cfg.n_hf                 = n_hf;
    cfg.Lmax                 = lmax;
    srsran_pbch_msg_nr_t msg = {};
    if (srsran_pbch_nr_decode(&q, &cfg, grid, ce, &msg) < 0) {
      return 6;
    }
    char got[32] = {};
    for (int i = 0; i < 24; i++) {
      got[i] = msg.payload[i] ? '1' : '0';
    }
    int ok = msg.crc && strcmp(got, bits) == 0 && msg.sfn_4lsb == (sfn % 16) && msg.hrf == (hrf != 0) &&
             ((lmax == 64) ? msg.ssb_idx == issb : (msg.k_ssb_msb == kmsb && idx == (lmax == 4 ? issb % 4 : issb))) &&
             (lmax != 4 || n_hf == hrf);
    total++;
    good += ok;
    if (!ok) {
      printf("FAIL lmax=%u issb=%u cell=%u crc=%d ibar=%u ssb=%u\n", lmax, issb, cell, msg.crc, ibar, msg.ssb_idx);
    }
  }
  printf("%d/%d blocks decoded by srsRAN\n", good, total);
  return good == total ? 0 : 1;
}
