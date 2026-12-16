# Ternary Cap-Set Growth Constant Lower Bound: C_4a > 1393572713/625000000 = 2.2297163408

Standalone AST-zero-float exact-integer certificate establishing

  C_4 > 1393572713 / 625000000 = 2.2297163408,

improving on [Don2026-4a] (2.2297163382) by +2.6e-9.

## Upgrades

Building on the 10-row `(2,2,2,2,2)` flag table (`1,379` edges,
`eta = 175089423675/549755813888`) and `Sync27` alphabet of [Don2026-4a]:

1. Extended the weight-10 distance-4 integer-partition pivot code on `{0..23}`
   from `S <= 28` (`833` codewords) to `S <= 36` (`2,651` codewords, `+1,818`
   new codewords), raising `B(126) > 322043350766 / 10^12`.
2. Tuned `c = 126` and block lengths `(b_s, b_v, b_p, b_q) = (249, 635, 140, 181)`.
3. Executed 4 exact rational bootstrap rounds from `z_0 = 2` using exact 2D
   inclusion-exclusion (`K_all - B_{1 U 2}`) in every round:
   `2 -> 2.2293681038 -> 2.2297158381 -> 2.2297163400 -> 2.2297163408`.

## Verification

```bash
python3 -W error verify_c4a.py
```

- Pure Python stdlib (`int` + `Fraction`), 0 AST float violations.
- Verifies FlagTable22222, all 2,651 pivot codewords via exact weight-9
  deletion-set injectivity (proving all 3,512,575 pairs have Hamming distance
  >= 4), all 19,683 Sync27 triples, all 16 unrounded 40-digit rate tests,
  all 4 exact 1,072-digit 2D walk matrices, and rejects 6/6 negative controls.
- Runtime: ~15.2s, peak RSS ~72.1 MB.
- `c4a_cert.json` SHA-256: `2665c2c81f5e8b6336f71e8831ae87b8d59572595658b4f83bb2113175314c26`.
