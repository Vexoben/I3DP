---- MODULE Simple_IndProofs ----
EXTENDS Simple, TLAPS

\* I3DP result source:
\* outputs/benchmarks/Simple.out
\* Proof uses TypeOK.

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ \A i \in 0..(N-1) : x[i] = 0 => pc[i] = "a"

THEOREM Init => IndAuto
  BY NAssump, Z3 DEF Init, IndAuto, TypeOK, Safety, ProcSet

THEOREM IndAuto /\ Next => IndAuto'
  BY NAssump, Z3 DEF IndAuto, Next, proc, a, b, TypeOK, Safety

====
