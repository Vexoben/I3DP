---- MODULE toy_consensus_epr_IndProofs ----
EXTENDS toy_consensus_epr, FiniteSetTheorems, TLAPS

\* I3DP result source:
\* outputs/benchmarks/toy_consensus_epr.out
\* Proof uses TypeOK.
\* Invariants match APERIODIC InvInput.

AXIOM QuorumType == Quorum \subseteq SUBSET Node
AXIOM NodeFinite == IsFiniteSet(Node)
AXIOM ValueFinite == IsFiniteSet(Value)
AXIOM QuorumsAreNonEmpty == \A Q \in Quorum : Q # {}
AXIOM QuorumsExist == Quorum # {}
AXIOM ValueNonEmpty == Value # {}
AXIOM NodeNonEmpty == Node # {}
AXIOM QuorumsIntersect == \A Q1, Q2 \in Quorum : Q1 \cap Q2 # {}

StrConj_4 ==
  \A n \in Node, v \in Value :
      <<n,v>> \in vote => n \in voted

StrConj_5 ==
  \A v \in decided :
      \E Q \in Quorum : \A n \in Q : <<n,v>> \in vote

StrConj_6 ==
  \A n \in Node, i \in Value, j \in Value :
      <<n,i>> \in vote /\ <<n,j>> \in vote => i = j

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ StrConj_4
  /\ StrConj_5
  /\ StrConj_6

\* ---------------------------------------------------------------------------
\* Proof bodies adapted from APERIODIC proof draft.
\* ---------------------------------------------------------------------------

THEOREM Init_Implies_TypeOK_1 ==
Init => TypeOK
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF Init, TypeOK

THEOREM Init_Implies_Safety_2 ==
Init => Safety
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF Init, Safety

THEOREM Init_Implies_StrConj_4_3 ==
Init => StrConj_4
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF Init, StrConj_4

THEOREM Init_Implies_StrConj_5_4 ==
Init => StrConj_5
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF Init, StrConj_5

THEOREM Init_Implies_StrConj_6_5 ==
Init => StrConj_6
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF Init, StrConj_6

THEOREM Init_Implies_IndAuto ==
Init => IndAuto
BY Init_Implies_TypeOK_1, Init_Implies_Safety_2, Init_Implies_StrConj_4_3, Init_Implies_StrConj_5_4, Init_Implies_StrConj_6_5 DEF IndAuto

\* Action 1: CastVote

THEOREM A1_Action1_Preserves_TypeOK_voted_1_1_1_1 ==
ASSUME IndAuto, NEW i \in Node, NEW v \in Value, CastVote(i, v)
PROVE voted' \in SUBSET Node
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF CastVote, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A1_Action1_Preserves_TypeOK_vote_1_1_1_2 ==
ASSUME IndAuto, NEW i \in Node, NEW v \in Value, CastVote(i, v)
PROVE vote' \in SUBSET (Node \X Value)
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF CastVote, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A1_Action1_Preserves_TypeOK_decided_1_1_1_3 ==
ASSUME IndAuto, NEW i \in Node, NEW v \in Value, CastVote(i, v)
PROVE decided' \in SUBSET Value
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF CastVote, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A1_Action1_Preserves_TypeOK_1_1_1 ==
ASSUME IndAuto, NEW i \in Node, NEW v \in Value, CastVote(i, v)
PROVE TypeOK'
BY A1_Action1_Preserves_TypeOK_voted_1_1_1_1, A1_Action1_Preserves_TypeOK_vote_1_1_1_2, A1_Action1_Preserves_TypeOK_decided_1_1_1_3 DEF CastVote, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A1_Action1_Preserves_Safety_1_1_2 ==
ASSUME IndAuto, NEW i \in Node, NEW v \in Value, CastVote(i, v)
PROVE Safety'
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF CastVote, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A1_Action1_Preserves_StrConj_4_1_1_3 ==
ASSUME IndAuto, NEW i \in Node, NEW v \in Value, CastVote(i, v)
PROVE StrConj_4'
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF CastVote, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A1_Action1_Preserves_StrConj_5_1_1_4 ==
ASSUME IndAuto, NEW i \in Node, NEW v \in Value, CastVote(i, v)
PROVE StrConj_5'
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF CastVote, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A1_Action1_Preserves_StrConj_6_1_1_5 ==
ASSUME IndAuto, NEW i \in Node, NEW v \in Value, CastVote(i, v)
PROVE StrConj_6'
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF CastVote, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A1_Action1_Params_Preserves_IndAuto_1_1 ==
ASSUME IndAuto, NEW i \in Node, NEW v \in Value, CastVote(i, v)
PROVE IndAuto'
BY A1_Action1_Preserves_TypeOK_1_1_1, A1_Action1_Preserves_Safety_1_1_2, A1_Action1_Preserves_StrConj_4_1_1_3, A1_Action1_Preserves_StrConj_5_1_1_4, A1_Action1_Preserves_StrConj_6_1_1_5 DEF CastVote, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A1_Action1_Preserves_IndAuto_1 ==
ASSUME IndAuto, \E i \in Node, v \in Value : CastVote(i, v)
PROVE IndAuto'
PROOF
  <1>1. PICK i \in Node, v \in Value : CastVote(i, v)
    OBVIOUS
  <1>2. QED
    BY <1>1, A1_Action1_Params_Preserves_IndAuto_1_1

\* Action 2: Decide

THEOREM A2_Action2_Preserves_TypeOK_voted_2_1_1_1 ==
ASSUME IndAuto, NEW v \in Value, NEW Q \in Quorum, Decide(v, Q)
PROVE voted' \in SUBSET Node
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF ChosenAt, Decide, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A2_Action2_Preserves_TypeOK_vote_2_1_1_2 ==
ASSUME IndAuto, NEW v \in Value, NEW Q \in Quorum, Decide(v, Q)
PROVE vote' \in SUBSET (Node \X Value)
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF ChosenAt, Decide, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A2_Action2_Preserves_TypeOK_decided_2_1_1_3 ==
ASSUME IndAuto, NEW v \in Value, NEW Q \in Quorum, Decide(v, Q)
PROVE decided' \in SUBSET Value
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF ChosenAt, Decide, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A2_Action2_Preserves_TypeOK_2_1_1 ==
ASSUME IndAuto, NEW v \in Value, NEW Q \in Quorum, Decide(v, Q)
PROVE TypeOK'
BY A2_Action2_Preserves_TypeOK_voted_2_1_1_1, A2_Action2_Preserves_TypeOK_vote_2_1_1_2, A2_Action2_Preserves_TypeOK_decided_2_1_1_3 DEF ChosenAt, Decide, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A2_Action2_Preserves_Safety_2_1_2 ==
ASSUME IndAuto, NEW v \in Value, NEW Q \in Quorum, Decide(v, Q)
PROVE Safety'

THEOREM A2_Action2_Preserves_StrConj_4_2_1_3 ==
ASSUME IndAuto, NEW v \in Value, NEW Q \in Quorum, Decide(v, Q)
PROVE StrConj_4'
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF ChosenAt, Decide, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A2_Action2_Preserves_StrConj_5_2_1_4 ==
ASSUME IndAuto, NEW v \in Value, NEW Q \in Quorum, Decide(v, Q)
PROVE StrConj_5'
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF ChosenAt, Decide, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A2_Action2_Preserves_StrConj_6_2_1_5 ==
ASSUME IndAuto, NEW v \in Value, NEW Q \in Quorum, Decide(v, Q)
PROVE StrConj_6'
PROOF
  BY QuorumType, NodeFinite, ValueFinite, QuorumsAreNonEmpty, QuorumsExist, ValueNonEmpty, NodeNonEmpty, QuorumsIntersect DEF ChosenAt, Decide, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A2_Action2_Params_Preserves_IndAuto_2_1 ==
ASSUME IndAuto, NEW v \in Value, NEW Q \in Quorum, Decide(v, Q)
PROVE IndAuto'
BY A2_Action2_Preserves_TypeOK_2_1_1, A2_Action2_Preserves_Safety_2_1_2, A2_Action2_Preserves_StrConj_4_2_1_3, A2_Action2_Preserves_StrConj_5_2_1_4, A2_Action2_Preserves_StrConj_6_2_1_5 DEF ChosenAt, Decide, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

THEOREM A2_Action2_Preserves_IndAuto_2 ==
ASSUME IndAuto, \E v \in Value, Q \in Quorum : Decide(v, Q)
PROVE IndAuto'
PROOF
  <1>1. PICK v \in Value, Q \in Quorum : Decide(v, Q)
    OBVIOUS
  <1>2. QED
    BY <1>1, A2_Action2_Params_Preserves_IndAuto_2_1

THEOREM Next_Preserves_IndAuto ==
IndAuto /\ Next => IndAuto'
BY A1_Action1_Preserves_IndAuto_1, A2_Action2_Preserves_IndAuto_2 DEF ChosenAt, CastVote, Decide, Next, TypeOK, Safety, StrConj_4, StrConj_5, StrConj_6, IndAuto

====
