# SOS certificates: build, regenerate, check

`certificates/` holds the six exact sum-of-squares certificates in JSON. The
`PeraVerification/SosCert*.lean` files are generated from them by `gen2.py`.
Regeneration and the independent check need only Python 3 with the standard
library.

## Build the Lean certificate files

```sh
tools/sos/build_sos.sh 3
```

Each certificate chunk file needs about 4–15 GB of RAM while Lean's kernel
checks it, so the script builds them with a bounded number of parallel jobs
(default 2) and then runs `lake build`. Use 2–3 jobs, fewer on machines with
less memory. A fresh build with 3 jobs took about 41 minutes on a Ryzen 9 9950X
under WSL.

## Regenerate the Lean files

From the repository root, with `OUT` a new empty directory:

```sh
mkdir OUT
python3 tools/sos/gen2.py tools/sos/certificates/sos_169-400_7-50_1_1e-2.sos.json           certA      OUT 5000 2
python3 tools/sos/gen2.py tools/sos/certificates/sos_169-400_7-50_1_1_4_1e-2_P.sos.json     certB1     OUT 5000 16
python3 tools/sos/gen2.py tools/sos/certificates/sos_4225-10000_7-50_2_1_4_1e-1_PT.sos.json certB2     OUT 5000 16
python3 tools/sos/gen2.py tools/sos/certificates/sos_4238-10000_7-50_1_1e-2.sos.json         certA4238  OUT 5000 2
python3 tools/sos/gen2.py tools/sos/certificates/sos_4238-10000_7-50_1_1_4_1e-2_P.sos.json   certB14238 OUT 5000 16
python3 tools/sos/gen2.py tools/sos/certificates/sos_4238-10000_7-50_2_2_5_5e-2_PT.sos.json  certB24238 OUT 8000 96
```

The 160 files written to `OUT` are byte-identical to `PeraVerification/SosCert*.lean`:

```sh
for f in OUT/*.lean; do cmp "$f" "PeraVerification/$(basename "$f")"; done
```

## Check the certificates independently of Lean

`check_all.py` checks each identity exactly over the rationals, checks that
every multiplier is a sum of squares, and checks that the three certificates
of a set are consistent (same `t` and region split):

```sh
cd tools/sos
python3 check_all.py certificates/sos_169-400_7-50_1_1e-2.sos.json certificates/sos_169-400_7-50_1_1_4_1e-2_P.sos.json certificates/sos_4225-10000_7-50_2_1_4_1e-1_PT.sos.json
python3 check_all.py certificates/sos_4238-10000_7-50_1_1e-2.sos.json certificates/sos_4238-10000_7-50_1_1_4_1e-2_P.sos.json certificates/sos_4238-10000_7-50_2_2_5_5e-2_PT.sos.json
```

The first set gives `E* >= sqrt(169/400) = 0.65`, the second
`E* >= sqrt(2119/5000) ≈ 0.6509992`. Each check takes a few seconds.
