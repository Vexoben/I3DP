----------------------------- MODULE Consensus_IndProofs ------------------------------
EXTENDS Consensus, FiniteSetTheorems, TLAPS

\* I3DP result source:
\* outputs/benchmarks/Consensus.out
\* Proof uses TypeOK.

IndAuto ==
  /\ TypeOK
  /\ Safety

ASSUME Fin == IsFiniteSet(Value)

THEOREM Init => IndAuto
  <1> SUFFICES ASSUME Init
               PROVE IndAuto
    OBVIOUS
  <1>1. TypeOK
    BY Fin, FS_Subset, FS_EmptySet DEF Init, TypeOK
  <1>2. Safety
    <2>1. TypeOK
      BY <1>1
    <2>2. Cardinality(chosen) <= 1
      BY Fin, FS_EmptySet DEF Init
    <2>3. QED
      BY <2>1, <2>2 DEF Safety
  <1>3. QED
    BY <1>1, <1>2 DEF IndAuto

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. TypeOK'
    BY Fin, FS_Subset, FS_Singleton DEF Next, TypeOK
  <1>2. Safety'
    <2>1. TypeOK'
      BY <1>1
    <2>2. Cardinality(chosen') <= 1
      BY Fin, FS_Singleton DEF Next
    <2>3. QED
      BY <2>1, <2>2 DEF Safety
  <1>3. QED
    BY <1>1, <1>2 DEF IndAuto

=============================================================================
