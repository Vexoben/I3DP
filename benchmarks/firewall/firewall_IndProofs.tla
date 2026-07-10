---- MODULE firewall_IndProofs ----
EXTENDS firewall, TLAPS

\* I3DP result source:
\* outputs/benchmarks/firewall.out
\* Proof uses TypeOK.

StrConj_1 ==
  allowed_in = UNION {sent[i] : i \in {n \in Node : internal[n]}}

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ allowed_in = UNION {sent[i] : i \in {n \in Node : internal[n]}}

THEOREM Init => IndAuto
  BY DEF Init, TypeOK, Safety, StrConj_1, IndAuto

THEOREM IndAuto /\ Next => IndAuto'
  BY DEF Next, SendFromInternal, SendToInternal,
         TypeOK, Safety, StrConj_1, IndAuto

====
