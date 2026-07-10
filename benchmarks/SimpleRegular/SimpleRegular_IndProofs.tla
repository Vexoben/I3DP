---- MODULE SimpleRegular_IndProofs ----
EXTENDS SimpleRegular, TLAPS

\* I3DP result source:
\* outputs/benchmarks/SimpleRegular.out
\* Proof uses TypeOK.

StrConj_0 ==
  \A i \in 0..(N-1) : pc[i] = "b" => x[i] = {1}

StrConj_1 ==
  \A i \in 0..(N-1) : pc[i] = "Done" => x[i] = {1}

AuxConj_0 ==
  \A i \in 0..(N-1) : pc[i] # "a1" => 1 \in x[i]

AuxConj_1 ==
  \A i \in 0..(N-1) : pc[i] = "Done" => ~(0 \in x[i])

AuxConj_2 ==
  \A i \in 0..(N-1) : pc[i] = "b" => ~(0 \in x[i])

ProofInv ==
  /\ TypeOK
  /\ Safety
  /\ AuxConj_0
  /\ AuxConj_1
  /\ AuxConj_2

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ StrConj_0
  /\ StrConj_1

THEOREM Init => ProofInv
  BY NAssump DEF Init, ProofInv, TypeOK, Safety, AuxConj_0, AuxConj_1, AuxConj_2, ProcSet

THEOREM ProofInv /\ Next => ProofInv'
  BY NAssump DEF Next, ProofInv, TypeOK, Safety, AuxConj_0, AuxConj_1, AuxConj_2, a1, a2, b, proc, ProcSet

THEOREM ProofInv => IndAuto
  BY NAssump, Z3 DEF ProofInv, IndAuto, TypeOK, Safety, StrConj_0, StrConj_1, AuxConj_1, AuxConj_2

====
