---- MODULE MongoLoglessDynamicRaft_IndProofs ----
EXTENDS TLC, MongoLoglessDynamicRaft, FiniteSetTheorems, TLAPS

\* I3DP result source:
\* outputs/benchmarks/MongoLoglessDynamicRaft.success.out.bak
\* Proof uses TypeOK instead of TypeOKRandom.

StrConj_0 ==
  \A s \in Server : configVersion[s] >= 1

StrConj_5 ==
  \A s \in Server : \E t \in config[s] : currentTerm[t] >= configTerm[s]

StrConj_6 ==
  \A s \in Server : state[s] = Primary => configTerm[s] = currentTerm[s]

StrConj_8 ==
  \A s, t \in Server : QuorumsOverlap(config[s], config[t]) \/ ConfigDisabled(s) \/ ConfigDisabled(t)

StrConj_10 ==
  \A s, t \in Server : \A Q \in QuorumsAt(s) : \E n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s)

StrConj_11 ==
  \A s, t \in Server : (configTerm[s] = configTerm[t] /\ configVersion[s] = configVersion[t]) => config[s] = config[t]

StrConj_13 ==
  \A s \in Server : state[s] = Primary => \A t \in Server : configTerm[t] # configTerm[s] \/ configVersion[t] <= configVersion[s]

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ StrConj_0
  /\ StrConj_5
  /\ StrConj_6
  /\ StrConj_8
  /\ StrConj_10
  /\ StrConj_11
  /\ StrConj_13

ActiveConfigSet == {s \in Server : ~ConfigDisabled(s)}

ASSUME PrimaryAndSecondaryAreDifferent == Primary # Secondary
ASSUME ServerIsFinite == IsFiniteSet(Server)
ASSUME ServerIsNonempty == Server # {}
ASSUME InitTermType == InitTerm \in Nat
ASSUME InitTermIsZero == InitTerm = 0

LEMMA ExceptAtSame ==
ASSUME NEW f, NEW i \in DOMAIN f, NEW e
PROVE [f EXCEPT ![i] = e][i] = e
BY SMT

LEMMA ExceptAtOther ==
ASSUME NEW f, NEW i \in DOMAIN f, NEW e, NEW j \in DOMAIN f, j # i
PROVE [f EXCEPT ![i] = e][j] = f[j]
BY SMT

LEMMA NatPositiveDoubleStrictlyLarger ==
ASSUME NEW n \in Nat, n # 0
PROVE n + n > n
BY Z3

LEMMA NatGeTrans ==
ASSUME NEW a \in Nat, NEW b \in Nat, NEW c \in Nat,
       a >= b, b >= c
PROVE a >= c
BY Z3

LEMMA QuorumsOverlapIsCommutative ==
ASSUME TypeOK
PROVE \A conf1, conf2 \in SUBSET Server :
        QuorumsOverlap(conf1, conf2) <=> QuorumsOverlap(conf2, conf1)
PROOF
  <1>1. TAKE conf1, conf2 \in SUBSET Server
  <1>2. QuorumsOverlap(conf1, conf2) => QuorumsOverlap(conf2, conf1)
    <2>1. SUFFICES ASSUME QuorumsOverlap(conf1, conf2)
          PROVE QuorumsOverlap(conf2, conf1) OBVIOUS
    <2>2. \A qx \in Quorums(conf1), qy \in Quorums(conf2) : qx \cap qy # {} BY <2>1 DEF QuorumsOverlap
    <2>3. \A qy \in Quorums(conf2), qx \in Quorums(conf1) : qy \cap qx # {} BY <2>2
    <2>. QED BY <2>3 DEF QuorumsOverlap
  <1>3. QuorumsOverlap(conf2, conf1) => QuorumsOverlap(conf1, conf2)
    <2>1. SUFFICES ASSUME QuorumsOverlap(conf2, conf1)
          PROVE QuorumsOverlap(conf1, conf2) OBVIOUS
    <2>2. \A qx \in Quorums(conf2), qy \in Quorums(conf1) : qx \cap qy # {} BY <2>1 DEF QuorumsOverlap
    <2>3. \A qy \in Quorums(conf1), qx \in Quorums(conf2) : qy \cap qx # {} BY <2>2
    <2>. QED BY <2>3 DEF QuorumsOverlap
  <1>. QED BY <1>2, <1>3

LEMMA QuorumsExistForNonEmptySets ==
ASSUME NEW S, IsFiniteSet(S), S # {}
PROVE Quorums(S) # {}
PROOF
  <1>1. Cardinality(S) \in Nat BY FS_CardinalityType
  <1>2. Cardinality(S) # 0 BY <1>1, FS_EmptySet
  <1>3. Cardinality(S) >= 1 BY <1>1, <1>2, Z3
  <1>4. Cardinality(S) + Cardinality(S) > Cardinality(S) BY <1>1, <1>2, NatPositiveDoubleStrictlyLarger
  <1>5. Cardinality(S) * 2 = Cardinality(S) + Cardinality(S) BY <1>1, Z3
  <1>6. Cardinality(S) * 2 > Cardinality(S) BY <1>4, <1>5, Z3
  <1>7. S \in SUBSET(S) OBVIOUS
  <1>8. S \in Quorums(S) BY <1>6, <1>7 DEF Quorums
  <1>. QED BY <1>8

LEMMA QuorumsAreServerSubsets ==
ASSUME TypeOK, NEW s \in Server
PROVE Quorums(config[s]) \subseteq SUBSET Server
PROOF BY DEF Quorums, TypeOK

LEMMA StaticQuorumsOverlap ==
ASSUME NEW cfg \in SUBSET Server,
       NEW Q1 \in Quorums(cfg),
       NEW Q2 \in Quorums(cfg)
PROVE Q1 \cap Q2 # {}
PROOF
  <1>. IsFiniteSet(cfg) BY FS_Subset, ServerIsFinite
  <1>. IsFiniteSet(Q1) /\ IsFiniteSet(Q2) BY QuorumsAreServerSubsets, ServerIsFinite, FS_Subset DEF Quorums
  <1>. IsFiniteSet(Q1 \cap Q2) BY FS_Intersection
  <1>1. Q1 \in SUBSET cfg /\ Q2 \in SUBSET cfg BY QuorumsAreServerSubsets DEF Quorums, TypeOK
  <1>2. Cardinality(Q1) + Cardinality(Q2) <= Cardinality(cfg) + Cardinality(Q1 \cap Q2)
    <2>1. Cardinality(Q1 \cup Q2) = Cardinality(Q1) + Cardinality(Q2) - Cardinality(Q1 \cap Q2) BY FS_Union
    <2>2. Cardinality(Q1 \cup Q2) <= Cardinality(cfg) BY <1>1, FS_Subset, ServerIsFinite
    <2>3. QED BY <2>1, <2>2, FS_CardinalityType
  <1>3. Cardinality(Q1) + Cardinality(Q2) < Cardinality(Q1) + Cardinality(Q2) + Cardinality(Q1 \cap Q2)
    <2>1. Cardinality(Q1) * 2 > Cardinality(cfg) /\ Cardinality(Q2) * 2 > Cardinality(cfg) BY <1>1 DEF Quorums, TypeOK
    <2>2. Cardinality(Q1) + Cardinality(Q2) > Cardinality(cfg) BY <2>1, FS_CardinalityType, ServerIsFinite
    <2>3. QED BY <2>2, <1>2, FS_CardinalityType
  <1>4. Cardinality(Q1 \cap Q2) > 0 BY <1>3, FS_CardinalityType
  <1>5. QED BY <1>4, FS_EmptySet

COROLLARY ConfigQuorumsOverlap ==
ASSUME NEW cfg \in SUBSET Server
PROVE QuorumsOverlap(cfg, cfg)
PROOF BY StaticQuorumsOverlap DEF QuorumsOverlap

LEMMA QuorumsAreNonEmpty ==
ASSUME \/ config \in [Server -> SUBSET Server]
       \/ TypeOK,
       NEW s \in Server
PROVE \A Q \in Quorums(config[s]) : Q # {}
PROOF
  <1>. config \in [Server -> SUBSET Server] BY DEF TypeOK
  <1>. SUFFICES ASSUME \E Q \in Quorums(config[s]) : Q = {}
       PROVE FALSE OBVIOUS
  <1>. PICK Q \in Quorums(config[s]) : Q = {} OBVIOUS
  <1>1. Cardinality(Q) * 2 = 0
    <2>1. Cardinality(Q) = 0 BY FS_EmptySet
    <2>. QED BY <2>1, FS_CardinalityType
  <1>2. Cardinality(Q) * 2 > 0
    <2>1. Cardinality(config[s]) >= 0 /\ IsFiniteSet(config[s]) BY ServerIsFinite, FS_CardinalityType, FS_Subset DEF Quorums
    <2>2. Cardinality(Q) * 2 > Cardinality(config[s]) BY <2>1, FS_CardinalityType DEF Quorums
    <2>3. IsFiniteSet(Q) BY ServerIsFinite, FS_Subset DEF Quorums
    <2>. QED BY <2>1, <2>2, <2>3, FS_CardinalityType
  <1>. QED BY <1>1, <1>2

LEMMA NewerOrEqualConfigEquivalence ==
ASSUME NEW s \in Server,
       NEW t \in Server
PROVE IsNewerOrEqualConfig(s, t) <=> NewerOrEqualConfig(CV(s), CV(t))
BY DEF IsNewerConfig, NewerConfig, IsNewerOrEqualConfig, NewerOrEqualConfig, CV

LEMMA NewerIsNotSymmetric ==
ASSUME TypeOK,
       NEW s \in Server,
       NEW t \in Server
PROVE /\ IsNewerConfig(s, t) <=> ~IsNewerOrEqualConfig(t, s)
      /\ NewerConfig(CV(s), CV(t)) <=> ~NewerOrEqualConfig(CV(t), CV(s))
BY DEF IsNewerConfig, IsNewerOrEqualConfig, NewerConfig, NewerOrEqualConfig, CV, TypeOK

LEMMA NewerConfigEquivalence ==
ASSUME NEW s \in Server,
       NEW t \in Server
PROVE IsNewerConfig(s, t) <=> NewerConfig(CV(s), CV(t))
BY DEF IsNewerConfig, NewerConfig, CV

LEMMA NewerConfigHigherSecondPrecludesReverse ==
ASSUME NEW ci \in [1..2 -> Nat],
       NEW cj \in [1..2 -> Nat],
       ci[2] > cj[2]
PROVE ~NewerConfig(cj, ci)
PROOF
  <1>1. ~(cj[2] > ci[2]) BY Z3
  <1>2. ~(/\ cj[2] = ci[2]
           /\ cj[1] > ci[1]) BY Z3
  <1>. QED BY <1>1, <1>2 DEF NewerConfig

LEMMA NewerConfigEqualSecondHigherFirstPrecludesReverse ==
ASSUME NEW ci \in [1..2 -> Nat],
       NEW cj \in [1..2 -> Nat],
       ci[2] = cj[2],
       ci[1] > cj[1]
PROVE ~NewerConfig(cj, ci)
PROOF
  <1>1. ~(cj[2] > ci[2]) BY Z3
  <1>2. ~(/\ cj[2] = ci[2]
           /\ cj[1] > ci[1]) BY Z3
  <1>. QED BY <1>1, <1>2 DEF NewerConfig

LEMMA NewerConfigAsymmetricRaw ==
ASSUME NEW ci \in [1..2 -> Nat],
       NEW cj \in [1..2 -> Nat],
       NewerConfig(ci, cj)
PROVE ~NewerConfig(cj, ci)
PROOF
  <1>1. ci[2] > cj[2] => ~NewerConfig(cj, ci)
        BY NewerConfigHigherSecondPrecludesReverse
  <1>2. (ci[2] = cj[2] /\ ci[1] > cj[1]) => ~NewerConfig(cj, ci)
        BY NewerConfigEqualSecondHigherFirstPrecludesReverse
  <1>. QED BY <1>1, <1>2 DEF NewerConfig

LEMMA NewerConfigTransitiveRaw ==
ASSUME NEW ci \in [1..2 -> Nat],
       NEW cj \in [1..2 -> Nat],
       NEW ck \in [1..2 -> Nat],
       NewerConfig(ci, cj),
       NewerConfig(cj, ck)
PROVE NewerConfig(ci, ck)
PROOF
  <1>1. \/ ci[2] > cj[2]
        \/ /\ ci[2] = cj[2]
           /\ ci[1] > cj[1]
    BY DEF NewerConfig
  <1>2. \/ cj[2] > ck[2]
        \/ /\ cj[2] = ck[2]
           /\ cj[1] > ck[1]
    BY DEF NewerConfig
  <1>. QED BY <1>1, <1>2, Z3 DEF NewerConfig

LEMMA EqualConfigNotNewer ==
ASSUME NEW s \in Server,
       NEW t \in Server,
       configTerm[s] = configTerm[t],
       configVersion[s] = configVersion[t]
PROVE ~IsNewerConfig(s, t)
BY DEF IsNewerConfig

LEMMA IsNewerConfigAsymmetric ==
ASSUME TypeOK,
       NEW s \in Server,
       NEW t \in Server,
       IsNewerConfig(s, t)
PROVE ~IsNewerConfig(t, s)
PROOF
  <1>1. NewerConfig(CV(s), CV(t)) BY NewerConfigEquivalence
  <1>2. CV(s) \in [1..2 -> Nat] /\ CV(t) \in [1..2 -> Nat] BY DEF CV, TypeOK
  <1>3. ~NewerConfig(CV(t), CV(s)) BY <1>1, <1>2, NewerConfigAsymmetricRaw
  <1>. QED BY <1>3 DEF IsNewerConfig, NewerConfig, CV

LEMMA NewerOrEqualConfigTransitivity ==
ASSUME TypeOK,
       NEW s \in Server,
       NEW t \in Server,
       NEW u \in Server,
       IsNewerOrEqualConfig(s, t),
       IsNewerOrEqualConfig(t, u)
PROVE IsNewerOrEqualConfig(s, u)
BY DEF IsNewerConfig, IsNewerOrEqualConfig, NewerConfig, NewerOrEqualConfig, CV, TypeOK

LEMMA DisabledQuorumHasNewerWitness ==
ASSUME TypeOK,
       NEW s \in Server,
       NEW Q \in Quorums(config[s]),
       ConfigDisabled(s)
PROVE \E n \in Q : IsNewerConfig(n, s)
PROOF
  <1>1. PICK n \in Q : NewerConfig(CV(n), CV(s)) BY DEF ConfigDisabled
  <1>2. IsNewerConfig(n, s) BY <1>1 DEF IsNewerConfig, NewerConfig, CV
  <1>. WITNESS n \in Q
  <1>. QED BY <1>2

LEMMA ElectedLeadersInActiveConfigSet ==
ASSUME TypeOK,
       NEW s \in Server,
       NEW Q \in Quorums(config[s]),
       BecomeLeader(s, Q)
PROVE s \in ActiveConfigSet
PROOF
  <1>1. \A v \in Q : IsNewerOrEqualConfig(s, v) BY DEF BecomeLeader, CanVoteForConfig
  <1>2. \A v \in Q : NewerOrEqualConfig(CV(s), CV(v))
    BY <1>1, NewerOrEqualConfigEquivalence DEF Quorums, TypeOK
  <1>3. \A v \in Q : ~NewerConfig(CV(v), CV(s))
    BY <1>2, NewerIsNotSymmetric DEF Quorums, TypeOK
  <1>. QED BY <1>3 DEF ActiveConfigSet, ConfigDisabled, Quorums, TypeOK

LEMMA ElectedLeadersCurrentTermGreaterThanCurrentTerms ==
ASSUME IndAuto,
       NEW s \in Server,
       NEW Q \in Quorums(config[s]),
       BecomeLeader(s, Q)
PROVE \A t \in Server : currentTerm[s] >= currentTerm[t]
PROOF
  <1>. TAKE t \in Server
  <1>2. \A Q_0 \in QuorumsAt(s) : \E n \in Q_0 : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s)
    BY DEF IndAuto, StrConj_10
  <1>3. Q \in QuorumsAt(s) BY DEF QuorumsAt
  <1>4. PICK n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <1>2, <1>3
  <1>5. IsNewerOrEqualConfig(s, n) BY <1>4 DEF BecomeLeader, CanVoteForConfig, Quorums
  <1>6. ~IsNewerConfig(n, s)
    <2>1. TypeOK BY DEF IndAuto
    <2>2. n \in Server BY <1>4, <2>1 DEF Quorums, QuorumsAt, TypeOK
    <2>3. ASSUME /\ configTerm[s] = configTerm[n]
                  /\ configVersion[s] = configVersion[n]
          PROVE ~IsNewerConfig(n, s)
      <3>2. /\ configTerm[n] = configTerm[s]
            /\ configVersion[n] = configVersion[s]
        BY <2>3
      <3>. QED BY <2>2, <3>2, EqualConfigNotNewer
    <2>4. ASSUME IsNewerConfig(s, n)
          PROVE ~IsNewerConfig(n, s)
      <3>2. NewerConfig(CV(s), CV(n)) BY <2>4 DEF IsNewerConfig, NewerConfig, CV
      <3>3. CV(s) \in [1..2 -> Nat] /\ CV(n) \in [1..2 -> Nat] BY <2>1, <2>2 DEF CV, TypeOK
      <3>4. ~NewerConfig(CV(n), CV(s)) BY <3>2, <3>3, NewerConfigAsymmetricRaw
      <3>. QED BY <3>4 DEF IsNewerConfig, NewerConfig, CV
    <2>. QED BY <1>5, <2>3, <2>4 DEF IsNewerOrEqualConfig
  <1>7. currentTerm[n] >= currentTerm[t] BY <1>4, <1>6, Z3
  <1>8. currentTerm[s] >= currentTerm[n]
    BY <1>4 DEF BecomeLeader, CanVoteForConfig, Quorums, IndAuto, TypeOK
  <1>9. n \in Server BY <1>4 DEF Quorums, QuorumsAt, IndAuto, TypeOK
  <1>10. currentTerm[s] \in Nat /\ currentTerm[n] \in Nat /\ currentTerm[t] \in Nat
    BY <1>9 DEF IndAuto, TypeOK
  <1>11. currentTerm[s] >= currentTerm[t] BY <1>7, <1>8, <1>10, Z3
  <1>. QED BY <1>11

LEMMA StrConj5Witness ==
ASSUME IndAuto,
       NEW s \in Server
PROVE \E t \in config[s] : currentTerm[t] >= configTerm[s]
BY DEF IndAuto, StrConj_5

LEMMA ElectedLeadersCurrentTermGreaterThanConfigTerms ==
ASSUME IndAuto,
       NEW s \in Server,
       NEW Q \in Quorums(config[s]),
       BecomeLeader(s, Q)
PROVE \A t \in Server : currentTerm[s] >= configTerm[t]
PROOF
  <1>. TAKE t \in Server
  <1>1. PICK u \in config[t] : currentTerm[u] >= configTerm[t] BY StrConj5Witness
  <1>2. u \in Server BY <1>1 DEF IndAuto, TypeOK
  <1>3. \A x \in Server : currentTerm[s] >= currentTerm[x]
    BY ElectedLeadersCurrentTermGreaterThanCurrentTerms DEF IndAuto
  <1>4. currentTerm[s] >= currentTerm[u] BY <1>2, <1>3
  <1>5. currentTerm[s] \in Nat /\ currentTerm[u] \in Nat /\ configTerm[t] \in Nat
    BY <1>2 DEF IndAuto, TypeOK
  <1>6. currentTerm[s] >= configTerm[t] BY <1>1, <1>4, <1>5, Z3
  <1>. QED BY <1>6

LEMMA CurrentTermDisjImpliesPrimedWitness ==
ASSUME NEW n \in Server,
       NEW s \in Server,
       NEW t \in Server,
       currentTerm'[n] >= currentTerm'[t]
PROVE (currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s))'
BY DEF IsNewerConfig, CV

LEMMA NewerConfigDisjImpliesPrimedWitness ==
ASSUME NEW n \in Server,
       NEW s \in Server,
       NEW t \in Server,
       IsNewerConfig(n, s)'
PROVE (currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s))'
BY DEF IsNewerConfig, CV

LEMMA TypeOKAndNext ==
ASSUME TypeOK,
       ReconfigAction \/ SendConfigAction \/ BecomeLeaderAction \/ UpdateTermsAction
PROVE TypeOK'
PROOF
  <1>. QED BY DEF TypeOK, ReconfigAction, SendConfigAction, BecomeLeaderAction,
                    UpdateTermsAction, Reconfig, SendConfig, BecomeLeader,
                    UpdateTerms, UpdateTermsExpr

LEMMA ReconfigImpliesConfigTermUnchanged ==
ASSUME IndAuto,
       NEW s \in Server,
       NEW newConfig \in SUBSET Server,
       Reconfig(s, newConfig)
PROVE \A t \in Server : configTerm'[t] = configTerm[t] /\ currentTerm'[t] = currentTerm[t]
PROOF
  <1>1. state[s] = Primary BY DEF Reconfig
  <1>2. configTerm[s] = currentTerm[s] BY <1>1 DEF IndAuto, StrConj_6
  <1>3. currentTerm' = currentTerm BY DEF Reconfig
  <1>4. configTerm' = [configTerm EXCEPT ![s] = currentTerm[s]] BY DEF Reconfig
  <1>5. TypeOK BY DEF IndAuto
  <1>6. TAKE t \in Server
  <1>7. currentTerm'[t] = currentTerm[t] BY <1>3
  <1>8. CASE t = s
    <2>1. configTerm \in [Server -> Nat] BY <1>5 DEF TypeOK
    <2>2. s \in DOMAIN configTerm BY <2>1
    <2>3. [configTerm EXCEPT ![s] = currentTerm[s]][s] = currentTerm[s] BY <2>2, ExceptAtSame
    <2>4. configTerm'[s] = currentTerm[s] BY <1>4, <2>3
    <2>5. configTerm'[t] = currentTerm[s] BY <1>8, <2>4
    <2>6. configTerm[t] = currentTerm[s] BY <1>8, <1>2
    <2>7. configTerm'[t] = configTerm[t] BY <2>5, <2>6
    <2>8. currentTerm'[t] = currentTerm[t] BY <1>7
    <2>. QED BY <2>7, <2>8
  <1>9. CASE t # s
    <2>1. configTerm \in [Server -> Nat] BY <1>5 DEF TypeOK
    <2>2. s \in DOMAIN configTerm BY <2>1
    <2>3. t \in DOMAIN configTerm BY <2>1
    <2>4. [configTerm EXCEPT ![s] = currentTerm[s]][t] = configTerm[t]
      BY <2>2, <2>3, <1>9, ExceptAtOther
    <2>5. configTerm'[t] = [configTerm EXCEPT ![s] = currentTerm[s]][t] BY <1>4
    <2>6. configTerm'[t] = configTerm[t] BY <2>4, <2>5
    <2>7. currentTerm'[t] = currentTerm[t] BY <1>7
    <2>. QED BY <2>6, <2>7
  <1>. QED BY <1>8, <1>9

LEMMA ReconfigFacts ==
ASSUME IndAuto,
       NEW p \in Server,
       NEW newConfig \in SUBSET Server,
       Reconfig(p, newConfig)
PROVE /\ configTerm'[p] = currentTerm[p]
      /\ \A s \in Server : s # p => configTerm'[s] = configTerm[s]
      /\ \A s \in Server : s # p => configVersion'[s] = configVersion[s]
      /\ \A s \in Server : state'[s] = state[s]
      /\ \A s \in Server : currentTerm'[s] = currentTerm[s]
PROOF
  <1>1. state[p] = Primary BY DEF Reconfig
  <1>2. configTerm[p] = currentTerm[p] BY <1>1 DEF IndAuto, StrConj_6
  <1>3. configTerm' = [configTerm EXCEPT ![p] = currentTerm[p]] BY DEF Reconfig
  <1>4. TypeOK BY DEF IndAuto
  <1>5. configTerm \in [Server -> Nat] BY <1>4 DEF TypeOK
  <1>6. p \in DOMAIN configTerm BY <1>5
  <1>7. [configTerm EXCEPT ![p] = currentTerm[p]][p] = currentTerm[p] BY <1>6, ExceptAtSame
  <1>8. configTerm'[p] = currentTerm[p] BY <1>3, <1>7
  <1>9. \A s \in Server : s # p => configTerm'[s] = configTerm[s]
    <2>1. TAKE s \in Server
    <2>2. ASSUME s # p
          PROVE configTerm'[s] = configTerm[s]
      <3>1. configTerm'[s] = [configTerm EXCEPT ![p] = currentTerm[p]][s] BY <1>3
      <3>2. configTerm \in [Server -> Nat] BY <1>4 DEF TypeOK
      <3>3. p \in DOMAIN configTerm BY <3>2
      <3>4. s \in DOMAIN configTerm BY <3>2
      <3>5. [configTerm EXCEPT ![p] = currentTerm[p]][s] = configTerm[s]
        BY <3>3, <3>4, <2>2, ExceptAtOther
      <3>. QED BY <3>1, <3>5
    <2>. QED BY <2>2
  <1>10. configVersion' = [configVersion EXCEPT ![p] = configVersion[p] + 1] BY DEF Reconfig
  <1>11. \A s \in Server : s # p => configVersion'[s] = configVersion[s]
    <2>1. TAKE s \in Server
    <2>2. ASSUME s # p
          PROVE configVersion'[s] = configVersion[s]
      <3>1. configVersion'[s] = [configVersion EXCEPT ![p] = configVersion[p] + 1][s] BY <1>10
      <3>2. configVersion \in [Server -> Nat] BY <1>4 DEF TypeOK
      <3>3. p \in DOMAIN configVersion BY <3>2
      <3>4. s \in DOMAIN configVersion BY <3>2
      <3>5. [configVersion EXCEPT ![p] = configVersion[p] + 1][s] = configVersion[s]
        BY <3>3, <3>4, <2>2, ExceptAtOther
      <3>. QED BY <3>1, <3>5
    <2>. QED BY <2>2
  <1>12. \A s \in Server : state'[s] = state[s]
    <2>1. TAKE s \in Server
    <2>2. state' = state BY DEF Reconfig
    <2>. QED BY <2>2
  <1>13. \A s \in Server : currentTerm'[s] = currentTerm[s]
    <2>1. TAKE s \in Server
    <2>2. currentTerm' = currentTerm BY DEF Reconfig
    <2>. QED BY <2>2
  <1>14. /\ configTerm'[p] = currentTerm[p]
         /\ \A s \in Server : s # p => configTerm'[s] = configTerm[s]
    BY <1>8, <1>9
  <1>15. /\ \A s \in Server : s # p => configVersion'[s] = configVersion[s]
         /\ \A s \in Server : state'[s] = state[s]
         /\ \A s \in Server : currentTerm'[s] = currentTerm[s]
    BY <1>11, <1>12, <1>13
  <1>. QED BY <1>14, <1>15

LEMMA ReconfigCurrentTermUnchangedAt ==
ASSUME IndAuto,
       NEW p \in Server,
       NEW newConfig \in SUBSET Server,
       Reconfig(p, newConfig),
       NEW s \in Server
PROVE currentTerm'[s] = currentTerm[s]
BY DEF Reconfig

LEMMA ReconfigConfigTermAtPrimary ==
ASSUME IndAuto,
       NEW p \in Server,
       NEW newConfig \in SUBSET Server,
       Reconfig(p, newConfig)
PROVE configTerm'[p] = currentTerm[p]
PROOF
  <1>1. state[p] = Primary BY DEF Reconfig
  <1>2. configTerm[p] = currentTerm[p] BY <1>1 DEF IndAuto, StrConj_6
  <1>3. configTerm' = [configTerm EXCEPT ![p] = currentTerm[p]] BY DEF Reconfig
  <1>4. TypeOK BY DEF IndAuto
  <1>5. configTerm \in [Server -> Nat] BY <1>4 DEF TypeOK
  <1>6. p \in DOMAIN configTerm BY <1>5
  <1>7. [configTerm EXCEPT ![p] = currentTerm[p]][p] = currentTerm[p] BY <1>6, ExceptAtSame
  <1>. QED BY <1>3, <1>7

LEMMA ReconfigConfigAtPrimary ==
ASSUME IndAuto,
       NEW p \in Server,
       NEW newConfig \in SUBSET Server,
       Reconfig(p, newConfig)
PROVE config'[p] = newConfig
PROOF
  <1>1. config' = [config EXCEPT ![p] = newConfig] BY DEF Reconfig
  <1>2. TypeOK BY DEF IndAuto
  <1>3. config \in [Server -> SUBSET Server] BY <1>2 DEF TypeOK
  <1>4. p \in DOMAIN config BY <1>3
  <1>5. [config EXCEPT ![p] = newConfig][p] = newConfig BY <1>4, ExceptAtSame
  <1>. QED BY <1>1, <1>5

LEMMA ReconfigConfigTermUnchangedAt ==
ASSUME IndAuto,
       NEW p \in Server,
       NEW newConfig \in SUBSET Server,
       Reconfig(p, newConfig),
       NEW s \in Server,
       s # p
PROVE configTerm'[s] = configTerm[s]
PROOF
  <1>1. configTerm' = [configTerm EXCEPT ![p] = currentTerm[p]] BY DEF Reconfig
  <1>2. TypeOK BY DEF IndAuto
  <1>3. configTerm \in [Server -> Nat] BY <1>2 DEF TypeOK
  <1>4. p \in DOMAIN configTerm BY <1>3
  <1>5. s \in DOMAIN configTerm BY <1>3
  <1>6. [configTerm EXCEPT ![p] = currentTerm[p]][s] = configTerm[s]
    BY <1>4, <1>5, ExceptAtOther
  <1>. QED BY <1>1, <1>6

LEMMA ReconfigConfigVersionUnchangedAt ==
ASSUME IndAuto,
       NEW p \in Server,
       NEW newConfig \in SUBSET Server,
       Reconfig(p, newConfig),
       NEW s \in Server,
       s # p
PROVE configVersion'[s] = configVersion[s]
PROOF
  <1>1. configVersion' = [configVersion EXCEPT ![p] = configVersion[p] + 1] BY DEF Reconfig
  <1>2. TypeOK BY DEF IndAuto
  <1>3. configVersion \in [Server -> Nat] BY <1>2 DEF TypeOK
  <1>4. p \in DOMAIN configVersion BY <1>3
  <1>5. s \in DOMAIN configVersion BY <1>3
  <1>6. [configVersion EXCEPT ![p] = configVersion[p] + 1][s] = configVersion[s]
    BY <1>4, <1>5, ExceptAtOther
  <1>. QED BY <1>1, <1>6

LEMMA ReconfigStateUnchangedAt ==
ASSUME NEW p \in Server,
       NEW newConfig \in SUBSET Server,
       Reconfig(p, newConfig),
       NEW s \in Server
PROVE state'[s] = state[s]
BY DEF Reconfig

LEMMA ReconfigCVUnchangedAt ==
ASSUME IndAuto,
       NEW p \in Server,
       NEW newConfig \in SUBSET Server,
       Reconfig(p, newConfig),
       NEW s \in Server,
       s # p
PROVE CV(s)' = CV(s)
BY ReconfigConfigVersionUnchangedAt, ReconfigConfigTermUnchangedAt DEF CV

LEMMA SendConfigLeavesCurrentTermUnchanged ==
ASSUME NEW s \in Server,
       NEW t \in Server,
       SendConfig(s, t)
PROVE \A u \in Server : currentTerm'[u] = currentTerm[u]
PROOF BY DEF SendConfig

LEMMA SendConfigCurrentTermUnchangedAt ==
ASSUME NEW s \in Server,
       NEW t \in Server,
       SendConfig(s, t),
       NEW u \in Server
PROVE currentTerm'[u] = currentTerm[u]
PROOF
  <1>1. \A x \in Server : currentTerm'[x] = currentTerm[x]
    BY SendConfigLeavesCurrentTermUnchanged
  <1>. QED BY <1>1

LEMMA UpdateTermsCurrentTermMonotone ==
ASSUME TypeOK,
       NEW u \in Server,
       NEW v \in Server,
       UpdateTerms(u, v)
PROVE \A s \in Server : currentTerm'[s] >= currentTerm[s]
PROOF
  <1>1. currentTerm[u] > currentTerm[v] BY DEF UpdateTerms, UpdateTermsExpr
  <1>2. TAKE s \in Server
  <1>3. CASE s = v
    <2>1. currentTerm' = [currentTerm EXCEPT ![v] = currentTerm[u]] BY DEF UpdateTerms, UpdateTermsExpr
    <2>2. currentTerm \in [Server -> Nat] BY TypeOK DEF TypeOK
    <2>3. v \in DOMAIN currentTerm BY <2>2
    <2>4. [currentTerm EXCEPT ![v] = currentTerm[u]][v] = currentTerm[u] BY <2>3, ExceptAtSame
    <2>5. currentTerm'[v] = currentTerm[u] BY <2>1, <2>4
    <2>6. currentTerm'[s] = currentTerm[u] BY <1>3, <2>5
    <2>7. currentTerm[s] = currentTerm[v] BY <1>3
    <2>8. currentTerm'[s] > currentTerm[s] BY <1>1, <2>6, <2>7, Z3
    <2>. QED BY <2>8, Z3
  <1>4. CASE s # v
    <2>1. currentTerm' = [currentTerm EXCEPT ![v] = currentTerm[u]] BY DEF UpdateTerms, UpdateTermsExpr
    <2>2. currentTerm \in [Server -> Nat] BY TypeOK DEF TypeOK
    <2>3. v \in DOMAIN currentTerm BY <2>2
    <2>4. s \in DOMAIN currentTerm BY <2>2
    <2>5. [currentTerm EXCEPT ![v] = currentTerm[u]][s] = currentTerm[s]
      BY <2>3, <2>4, <1>4, ExceptAtOther
    <2>6. currentTerm'[s] = currentTerm[s] BY <2>1, <2>5
    <2>7. currentTerm[s] \in Nat BY <1>2, TypeOK DEF TypeOK
    <2>8. currentTerm'[s] >= currentTerm[s] BY <2>6, <2>7, Z3
    <2>. QED BY <2>8
  <1>. QED BY <1>3, <1>4

LEMMA BecomeLeaderTermFacts ==
ASSUME TypeOK,
       NEW p \in Server,
       NEW Q \in Quorums(config[p]),
       BecomeLeader(p, Q)
PROVE /\ currentTerm'[p] = currentTerm[p] + 1
      /\ configTerm'[p] = currentTerm[p] + 1
      /\ \A s \in Server : s # p => configTerm'[s] = configTerm[s]
      /\ \A s \in Server : s \notin Q => currentTerm'[s] = currentTerm[s]
      /\ \A s \in Q : currentTerm'[s] > currentTerm[s]
PROOF
  <1>1. /\ p \in config[p]
        /\ p \in Q
        /\ \A v \in Q : CanVoteForConfig(v, p, currentTerm[p] + 1)
        /\ currentTerm' = [s \in Server |-> IF s \in Q THEN currentTerm[p] + 1 ELSE currentTerm[s]]
        /\ state' = [s \in Server |->
                        IF s = p THEN Primary
                        ELSE IF s \in Q THEN Secondary
                        ELSE state[s]]
        /\ configTerm' = [configTerm EXCEPT ![p] = currentTerm[p] + 1]
        /\ UNCHANGED <<config, configVersion>>
    BY DEF BecomeLeader
  <1>2. currentTerm' = [s \in Server |-> IF s \in Q THEN currentTerm[p] + 1 ELSE currentTerm[s]] BY <1>1
  <1>3. currentTerm'[p] = currentTerm[p] + 1 BY Z3 DEF BecomeLeader
  <1>4. configTerm' = [configTerm EXCEPT ![p] = currentTerm[p] + 1] BY <1>1
  <1>5. [configTerm EXCEPT ![p] = currentTerm[p] + 1][p] = currentTerm[p] + 1
    <2>1. configTerm \in [Server -> Nat] BY TypeOK DEF TypeOK
    <2>2. p \in DOMAIN configTerm BY <2>1
    <2>. QED BY <2>2, ExceptAtSame
  <1>6. configTerm'[p] = currentTerm[p] + 1 BY <1>4, <1>5
  <1>7. \A s \in Server : s # p => configTerm'[s] = configTerm[s]
    <2>1. TAKE s \in Server
    <2>2. ASSUME s # p
          PROVE configTerm'[s] = configTerm[s]
      <3>1. configTerm'[s] = [configTerm EXCEPT ![p] = currentTerm[p] + 1][s] BY <1>4
      <3>2. [configTerm EXCEPT ![p] = currentTerm[p] + 1][s] = configTerm[s]
        <4>1. configTerm \in [Server -> Nat] BY TypeOK DEF TypeOK
        <4>2. p \in DOMAIN configTerm BY <4>1
        <4>3. s \in DOMAIN configTerm BY <4>1
        <4>. QED BY <4>2, <4>3, <2>2, ExceptAtOther
      <3>. QED BY <3>1, <3>2
    <2>. QED BY <2>2
  <1>8. \A s \in Server : s \notin Q => currentTerm'[s] = currentTerm[s]
    <2>1. TAKE s \in Server
    <2>2. CASE s \notin Q
      <3>. QED BY <1>2, <2>2
    <2>. QED BY <2>2
  <1>9. \A s \in Q : currentTerm'[s] > currentTerm[s]
    <2>1. TAKE s \in Q
    <2>2. currentTerm'[s] = [x \in Server |-> IF x \in Q THEN currentTerm[p] + 1 ELSE currentTerm[x]][s]
      BY <1>2
    <2>3. Q \in SUBSET config[p] BY DEF Quorums
    <2>4. s \in config[p] BY <2>1, <2>3
    <2>5. config[p] \subseteq Server BY TypeOK DEF TypeOK
    <2>6. s \in Server BY <2>4, <2>5
    <2>7. [x \in Server |-> IF x \in Q THEN currentTerm[p] + 1 ELSE currentTerm[x]][s]
          = currentTerm[p] + 1
      BY <2>1, <2>6
    <2>8. currentTerm'[s] = currentTerm[p] + 1 BY <2>2, <2>7
    <2>9. CanVoteForConfig(s, p, currentTerm[p] + 1) BY <1>1, <2>1
    <2>10. currentTerm[s] < currentTerm[p] + 1 BY <2>9 DEF CanVoteForConfig
    <2>. QED BY <2>8, <2>10, Z3
  <1>. QED BY <1>3, <1>6, <1>7, <1>8, <1>9

LEMMA BecomeLeaderCurrentTermMonotone ==
ASSUME TypeOK,
       NEW p \in Server,
       NEW Q \in Quorums(config[p]),
       BecomeLeader(p, Q)
PROVE \A s \in Server : currentTerm'[s] >= currentTerm[s]
PROOF
  <1>. TAKE s \in Server
  <1>1. CASE s \in Q
    <2>1. \A t \in Q : currentTerm'[t] > currentTerm[t] BY TypeOK, BecomeLeaderTermFacts
    <2>2. currentTerm'[s] > currentTerm[s] BY <1>1, <2>1
    <2>. QED BY <2>2, Z3
  <1>2. CASE s \notin Q
    <2>1. \A t \in Server : t \notin Q => currentTerm'[t] = currentTerm[t]
      BY TypeOK, BecomeLeaderTermFacts
    <2>2. currentTerm'[s] = currentTerm[s] BY <1>2, <2>1
    <2>3. currentTerm[s] \in Nat BY TypeOK DEF TypeOK
    <2>4. currentTerm'[s] >= currentTerm[s] BY <2>2, <2>3, Z3
    <2>. QED BY <2>4
  <1>. QED BY <1>1, <1>2

LEMMA BecomeLeaderConfigUnchangedAt ==
ASSUME NEW p \in Server,
       NEW Q \in Quorums(config[p]),
       BecomeLeader(p, Q),
       NEW s \in Server
PROVE config'[s] = config[s]
BY DEF BecomeLeader

LEMMA BecomeLeaderCVUnchangedAt ==
ASSUME TypeOK,
       NEW p \in Server,
       NEW Q \in Quorums(config[p]),
       BecomeLeader(p, Q),
       NEW s \in Server,
       s # p
PROVE CV(s)' = CV(s)
PROOF
  <1>1. configTerm' = [configTerm EXCEPT ![p] = currentTerm[p] + 1] BY DEF BecomeLeader
  <1>2. configTerm \in [Server -> Nat] BY TypeOK DEF TypeOK
  <1>3. p \in DOMAIN configTerm BY <1>2
  <1>4. s \in DOMAIN configTerm BY <1>2
  <1>5. [configTerm EXCEPT ![p] = currentTerm[p] + 1][s] = configTerm[s]
    BY <1>3, <1>4, ExceptAtOther
  <1>6. configTerm'[s] = configTerm[s] BY <1>1, <1>5
  <1>7. configVersion'[s] = configVersion[s] BY DEF BecomeLeader
  <1>. QED BY <1>6, <1>7 DEF CV

LEMMA BecomeLeaderConfigTermUnchangedAt ==
ASSUME TypeOK,
       NEW p \in Server,
       NEW Q \in Quorums(config[p]),
       BecomeLeader(p, Q),
       NEW s \in Server,
       s # p
PROVE configTerm'[s] = configTerm[s]
PROOF
  <1>1. configTerm' = [configTerm EXCEPT ![p] = currentTerm[p] + 1] BY DEF BecomeLeader
  <1>2. configTerm \in [Server -> Nat] BY TypeOK DEF TypeOK
  <1>3. p \in DOMAIN configTerm BY <1>2
  <1>4. s \in DOMAIN configTerm BY <1>2
  <1>5. [configTerm EXCEPT ![p] = currentTerm[p] + 1][s] = configTerm[s]
    BY <1>3, <1>4, ExceptAtOther
  <1>. QED BY <1>1, <1>5

LEMMA BecomeLeaderConfigTermAtPrimary ==
ASSUME TypeOK,
       NEW p \in Server,
       NEW Q \in Quorums(config[p]),
       BecomeLeader(p, Q)
PROVE configTerm'[p] = currentTerm[p] + 1
PROOF
  <1>1. configTerm' = [configTerm EXCEPT ![p] = currentTerm[p] + 1] BY DEF BecomeLeader
  <1>2. configTerm \in [Server -> Nat] BY TypeOK DEF TypeOK
  <1>3. p \in DOMAIN configTerm BY <1>2
  <1>4. [configTerm EXCEPT ![p] = currentTerm[p] + 1][p] = currentTerm[p] + 1
    BY <1>3, ExceptAtSame
  <1>. QED BY <1>1, <1>4

LEMMA BecomeLeaderCurrentTermAtLeader ==
ASSUME NEW p \in Server,
       NEW Q \in Quorums(config[p]),
       BecomeLeader(p, Q)
PROVE currentTerm'[p] = currentTerm[p] + 1
BY Z3 DEF BecomeLeader

LEMMA BecomeLeaderCurrentTermUnchangedAt ==
ASSUME NEW p \in Server,
       NEW Q \in Quorums(config[p]),
       BecomeLeader(p, Q),
       NEW s \in Server,
       s \notin Q
PROVE currentTerm'[s] = currentTerm[s]
BY DEF BecomeLeader

LEMMA BecomeLeaderCurrentTermRaisedAt ==
ASSUME NEW p \in Server,
       NEW Q \in Quorums(config[p]),
       BecomeLeader(p, Q),
       NEW s \in Server,
       s \in Q
PROVE currentTerm'[s] > currentTerm[s]
BY Z3 DEF BecomeLeader, CanVoteForConfig

LEMMA UpdateTermsFacts ==
ASSUME IndAuto,
       NEW u \in Server,
       NEW v \in Server,
       UpdateTerms(u, v)
PROVE /\ state'[v] = Secondary
      /\ \A s \in Server : s # v => state'[s] = state[s]
      /\ \A s \in Server : s # v => currentTerm'[s] = currentTerm[s]
      /\ \A s \in Server : configTerm'[s] = configTerm[s]
      /\ \A s \in Server : configVersion'[s] = configVersion[s]
PROOF
  <1>1. state' = [state EXCEPT ![v] = Secondary] BY DEF UpdateTerms, UpdateTermsExpr
  <1>2. TypeOK BY DEF IndAuto
  <1>3. state \in [Server -> {Secondary, Primary}] BY <1>2 DEF TypeOK
  <1>4. v \in DOMAIN state BY <1>3
  <1>5. [state EXCEPT ![v] = Secondary][v] = Secondary BY <1>4, ExceptAtSame
  <1>6. state'[v] = Secondary BY <1>1, <1>5
  <1>7. \A s \in Server : s # v => state'[s] = state[s]
    <2>1. TAKE s \in Server
    <2>2. CASE s # v
      <3>1. state \in [Server -> {Secondary, Primary}] BY <1>2 DEF TypeOK
      <3>2. v \in DOMAIN state BY <3>1
      <3>3. s \in DOMAIN state BY <3>1
      <3>4. [state EXCEPT ![v] = Secondary][s] = state[s]
        BY <3>2, <3>3, <2>2, ExceptAtOther
      <3>5. state'[s] = state[s] BY <1>1, <3>4
      <3>. QED BY <3>5
    <2>. QED BY <2>2
  <1>8. \A s \in Server : s # v => currentTerm'[s] = currentTerm[s]
    <2>1. TAKE s \in Server
    <2>2. CASE s # v
      <3>1. currentTerm' = [currentTerm EXCEPT ![v] = currentTerm[u]] BY DEF UpdateTerms, UpdateTermsExpr
      <3>2. currentTerm \in [Server -> Nat] BY <1>2 DEF TypeOK
      <3>3. v \in DOMAIN currentTerm BY <3>2
      <3>4. s \in DOMAIN currentTerm BY <3>2
      <3>5. [currentTerm EXCEPT ![v] = currentTerm[u]][s] = currentTerm[s]
        BY <3>3, <3>4, <2>2, ExceptAtOther
      <3>6. currentTerm'[s] = currentTerm[s] BY <3>1, <3>5
      <3>. QED BY <3>6
    <2>. QED BY <2>2
  <1>9. configTerm' = configTerm /\ configVersion' = configVersion BY DEF UpdateTerms
  <1>10. \A s \in Server : configTerm'[s] = configTerm[s] BY <1>9
  <1>11. \A s \in Server : configVersion'[s] = configVersion[s] BY <1>9
  <1>. QED BY <1>6, <1>7, <1>8, <1>10, <1>11

LEMMA UpdateTermsConfigTermUnchangedAt ==
ASSUME NEW u \in Server,
       NEW v \in Server,
       UpdateTerms(u, v),
       NEW s \in Server
PROVE configTerm'[s] = configTerm[s]
BY DEF UpdateTerms

LEMMA UpdateTermsConfigVersionUnchangedAt ==
ASSUME NEW u \in Server,
       NEW v \in Server,
       UpdateTerms(u, v),
       NEW s \in Server
PROVE configVersion'[s] = configVersion[s]
BY DEF UpdateTerms

LEMMA UpdateTermsStateUnchangedAt ==
ASSUME IndAuto,
       NEW u \in Server,
       NEW v \in Server,
       UpdateTerms(u, v),
       NEW s \in Server,
       s # v
PROVE state'[s] = state[s]
PROOF
  <1>1. state' = [state EXCEPT ![v] = Secondary] BY DEF UpdateTerms, UpdateTermsExpr
  <1>2. TypeOK BY DEF IndAuto
  <1>3. state \in [Server -> {Secondary, Primary}] BY <1>2 DEF TypeOK
  <1>4. v \in DOMAIN state BY <1>3
  <1>5. s \in DOMAIN state BY <1>3
  <1>6. [state EXCEPT ![v] = Secondary][s] = state[s] BY <1>4, <1>5, ExceptAtOther
  <1>. QED BY <1>1, <1>6

LEMMA UpdateTermsCurrentTermUnchangedAt ==
ASSUME IndAuto,
       NEW u \in Server,
       NEW v \in Server,
       UpdateTerms(u, v),
       NEW s \in Server,
       s # v
PROVE currentTerm'[s] = currentTerm[s]
PROOF
  <1>1. currentTerm' = [currentTerm EXCEPT ![v] = currentTerm[u]] BY DEF UpdateTerms, UpdateTermsExpr
  <1>2. TypeOK BY DEF IndAuto
  <1>3. currentTerm \in [Server -> Nat] BY <1>2 DEF TypeOK
  <1>4. v \in DOMAIN currentTerm BY <1>3
  <1>5. s \in DOMAIN currentTerm BY <1>3
  <1>6. [currentTerm EXCEPT ![v] = currentTerm[u]][s] = currentTerm[s]
    BY <1>4, <1>5, ExceptAtOther
  <1>. QED BY <1>1, <1>6

LEMMA UpdateTermsPreservesConfigDisabled ==
ASSUME NEW u \in Server,
       NEW v \in Server,
       UpdateTerms(u, v)
PROVE \A s \in Server : ConfigDisabled(s)' <=> ConfigDisabled(s)
BY DEF UpdateTerms, ConfigDisabled, CV, NewerConfig

LEMMA NewerConfigMonotoneLeft ==
ASSUME TypeOK,
       TypeOK',
       NEW n \in Server,
       NEW t \in Server,
       NewerConfig(CV(n), CV(t)),
       NewerOrEqualConfig(CV(n)', CV(n))
PROVE NewerConfig(CV(n)', CV(t))
PROOF
  <1>0. TypeOK' OBVIOUS
  <1>1. CASE CV(n)' = CV(n)
    <2>. QED BY <1>1 DEF NewerConfig
  <1>2. CASE NewerConfig(CV(n)', CV(n))
    <2>1. CASE CV(n)'[2] > CV(n)[2]
      <3>1. CASE CV(n)[2] > CV(t)[2]
        <4>1. (CV(n)')[2] = configTerm'[n] BY DEF CV
        <4>2. CV(n)[2] = configTerm[n] BY DEF CV
        <4>3. CV(t)[2] = configTerm[t] BY DEF CV
        <4>4. configTerm[n] \in Nat BY TypeOK DEF TypeOK
        <4>5. configTerm[t] \in Nat BY TypeOK DEF TypeOK
        <4>6. configTerm'[n] > configTerm[n] BY <2>1, <4>1, <4>2, Z3
        <4>7. configTerm'[n] \in Nat BY <1>0 DEF TypeOK
        <4>8. configTerm'[n] >= configTerm[n] + 1 BY <4>4, <4>6, <4>7, Z3
        <4>9. configTerm[n] > configTerm[t] BY <3>1, <4>2, <4>3, Z3
        <4>10. configTerm'[n] > configTerm[t]
          <5>1. configTerm'[n] >= configTerm[n] + 1 BY <4>8
          <5>2. configTerm[n] >= configTerm[t] + 1 BY <4>4, <4>5, <4>9, Z3
          <5>3. configTerm'[n] >= configTerm[t] + 2 BY <4>7, <4>4, <4>5, <5>1, <5>2, Z3
          <5>. QED BY <4>7, <4>5, <5>3, Z3
        <4>11. (CV(n)')[2] > CV(t)[2] BY <4>1, <4>3, <4>10, Z3
        <4>. QED BY <4>11 DEF NewerConfig
      <3>2. CASE /\ CV(n)[2] = CV(t)[2]
                   /\ CV(n)[1] > CV(t)[1]
        <4>1. (CV(n)')[2] = configTerm'[n] BY DEF CV
        <4>2. CV(n)[2] = configTerm[n] BY DEF CV
        <4>3. CV(t)[2] = configTerm[t] BY DEF CV
        <4>4. configTerm'[n] > configTerm[n] BY <2>1, <4>1, <4>2, Z3
        <4>5. configTerm[n] = configTerm[t] BY <3>2, <4>2, <4>3, Z3
        <4>6. (CV(n)')[2] > CV(n)[2] BY <2>1, Z3
        <4>7. CV(n)[2] = CV(t)[2] BY <3>2, Z3
        <4>8. (CV(n)')[2] > CV(t)[2] BY <4>6, <4>7, Z3
        <4>. QED BY <4>8 DEF NewerConfig
      <3>. QED BY <2>1, <3>1, <3>2 DEF NewerConfig
    <2>2. CASE /\ CV(n)'[2] = CV(n)[2]
                 /\ CV(n)'[1] > CV(n)[1]
      <3>1. CASE CV(n)[2] > CV(t)[2]
        <4>1. (CV(n)')[2] = configTerm'[n] BY DEF CV
        <4>2. CV(n)[2] = configTerm[n] BY DEF CV
        <4>3. CV(t)[2] = configTerm[t] BY DEF CV
        <4>4a. (CV(n)')[2] = CV(n)[2] BY <2>2, Z3
        <4>4. configTerm'[n] = configTerm[n] BY <4>1, <4>2, <4>4a, Z3
        <4>5. configTerm[n] > configTerm[t] BY <3>1, <4>2, <4>3, Z3
        <4>6. (CV(n)')[2] > CV(t)[2] BY <4>1, <4>2, <4>3, <4>4, <4>5, Z3
        <4>. QED BY <4>6 DEF NewerConfig
      <3>2. CASE /\ CV(n)[2] = CV(t)[2]
                   /\ CV(n)[1] > CV(t)[1]
        <4>1. (CV(n)')[2] = configTerm'[n] BY DEF CV
        <4>2. (CV(n)')[1] = configVersion'[n] BY DEF CV
        <4>3. CV(n)[2] = configTerm[n] BY DEF CV
        <4>4. CV(n)[1] = configVersion[n] BY DEF CV
        <4>5. CV(t)[2] = configTerm[t] BY DEF CV
        <4>6. CV(t)[1] = configVersion[t] BY DEF CV
        <4>7a. (CV(n)')[2] = CV(n)[2] BY <2>2, Z3
        <4>7. configTerm'[n] = configTerm[n] BY <4>1, <4>3, <4>7a, Z3
        <4>8. configVersion'[n] > configVersion[n] BY <2>2, <4>2, <4>4, Z3
        <4>9. configTerm[n] = configTerm[t] BY <3>2, <4>3, <4>5, Z3
        <4>10. configVersion[n] > configVersion[t] BY <3>2, <4>4, <4>6, Z3
        <4>11. (CV(n)')[2] = CV(t)[2] BY <4>1, <4>3, <4>5, <4>7, <4>9, Z3
        <4>12. configVersion[n] \in Nat BY TypeOK DEF TypeOK
        <4>13. configVersion[t] \in Nat BY TypeOK DEF TypeOK
        <4>14. configVersion'[n] \in Nat BY <1>0 DEF TypeOK
        <4>15. configVersion'[n] > configVersion[t]
          <5>1. configVersion'[n] >= configVersion[n] + 1 BY <4>14, <4>12, <4>8, Z3
          <5>2. configVersion[n] >= configVersion[t] + 1 BY <4>12, <4>13, <4>10, Z3
          <5>3. configVersion'[n] >= configVersion[t] + 2 BY <4>14, <4>12, <4>13, <5>1, <5>2, Z3
          <5>. QED BY <4>14, <4>13, <5>3, Z3
        <4>16. (CV(n)')[1] > CV(t)[1] BY <4>2, <4>6, <4>15, Z3
        <4>. QED BY <4>11, <4>16 DEF NewerConfig
      <3>. QED BY <2>2, <3>1, <3>2 DEF NewerConfig
    <2>. QED BY <1>2, <2>1, <2>2 DEF NewerConfig
  <1>. QED BY <1>1, <1>2 DEF NewerOrEqualConfig

LEMMA SendConfigImpliesNewerOrEqualConfig ==
ASSUME TypeOK,
       NEW s \in Server,
       NEW t \in Server,
       SendConfig(s, t)
PROVE /\ NewerConfig(CV(t)', CV(t))
      /\ \A u \in Server : u # t => CV(u)' = CV(u)
      /\ \A u \in Server : NewerOrEqualConfig(CV(u)', CV(u))
PROOF
  <1>1. NewerConfig(CV(t)', CV(t))
    <2>1. NewerConfig(CV(s), CV(t)) BY NewerConfigEquivalence DEF SendConfig, TypeOK
    <2>. QED BY <2>1 DEF SendConfig, NewerConfig, CV, TypeOK
  <1>2. \A u \in Server : u # t => CV(u)' = CV(u) BY DEF SendConfig, CV, TypeOK
  <1>3. \A u \in Server : NewerOrEqualConfig(CV(u)', CV(u))
    BY <1>1, <1>2 DEF NewerOrEqualConfig, NewerConfig, CV, TypeOK
  <1>. QED BY <1>1, <1>2, <1>3

LEMMA SendConfigCVMonotoneAt ==
ASSUME TypeOK,
       NEW s \in Server,
       NEW t \in Server,
       NEW n \in Server,
       SendConfig(s, t)
PROVE NewerOrEqualConfig(CV(n)', CV(n))
PROOF
  <1>1. CASE n = t
    <2>1. NewerConfig(CV(t)', CV(t)) BY SendConfigImpliesNewerOrEqualConfig
    <2>. QED BY <1>1, <2>1 DEF NewerOrEqualConfig
  <1>2. CASE n # t
    <2>1. \A u \in Server : u # t => CV(u)' = CV(u)
      BY SendConfigImpliesNewerOrEqualConfig
    <2>2. CV(n)' = CV(n) BY <2>1, <1>2
    <2>. QED BY <2>2 DEF NewerOrEqualConfig
  <1>. QED BY <1>1, <1>2

LEMMA SendConfigConfigTermAtRecipient ==
ASSUME TypeOK,
       NEW u \in Server,
       NEW v \in Server,
       SendConfig(u, v)
PROVE configTerm'[v] = configTerm[u]
PROOF
  <1>1. configTerm' = [configTerm EXCEPT ![v] = configTerm[u]] BY DEF SendConfig
  <1>2. v \in DOMAIN configTerm BY TypeOK DEF TypeOK
  <1>3. [configTerm EXCEPT ![v] = configTerm[u]][v] = configTerm[u] BY <1>2, ExceptAtSame
  <1>. QED BY <1>1, <1>3

LEMMA SendConfigConfigTermOutsideRecipient ==
ASSUME TypeOK,
       NEW u \in Server,
       NEW v \in Server,
       SendConfig(u, v)
PROVE \A t \in Server : t # v => configTerm'[t] = configTerm[t]
PROOF
  <1>1. configTerm' = [configTerm EXCEPT ![v] = configTerm[u]] BY DEF SendConfig
  <1>2. TAKE t \in Server
  <1>3. ASSUME t # v
        PROVE configTerm'[t] = configTerm[t]
    <2>1. t \in DOMAIN configTerm BY TypeOK DEF TypeOK
    <2>2. [configTerm EXCEPT ![v] = configTerm[u]][t] = configTerm[t]
      BY <1>3, <2>1, ExceptAtOther
    <2>. QED BY <1>1, <2>2
  <1>. QED BY <1>2, <1>3

LEMMA SendConfigConfigVersionAtRecipient ==
ASSUME TypeOK,
       NEW u \in Server,
       NEW v \in Server,
       SendConfig(u, v)
PROVE configVersion'[v] = configVersion[u]
PROOF
  <1>1. configVersion' = [configVersion EXCEPT ![v] = configVersion[u]] BY DEF SendConfig
  <1>2. v \in DOMAIN configVersion BY TypeOK DEF TypeOK
  <1>3. [configVersion EXCEPT ![v] = configVersion[u]][v] = configVersion[u] BY <1>2, ExceptAtSame
  <1>. QED BY <1>1, <1>3

LEMMA SendConfigConfigVersionOutsideRecipient ==
ASSUME TypeOK,
       NEW u \in Server,
       NEW v \in Server,
       SendConfig(u, v)
PROVE \A t \in Server : t # v => configVersion'[t] = configVersion[t]
PROOF
  <1>1. configVersion' = [configVersion EXCEPT ![v] = configVersion[u]] BY DEF SendConfig
  <1>2. TAKE t \in Server
  <1>3. ASSUME t # v
        PROVE configVersion'[t] = configVersion[t]
    <2>1. t \in DOMAIN configVersion BY TypeOK DEF TypeOK
    <2>2. [configVersion EXCEPT ![v] = configVersion[u]][t] = configVersion[t]
      BY <1>3, <2>1, ExceptAtOther
    <2>. QED BY <1>1, <2>2
  <1>. QED BY <1>2, <1>3

LEMMA SendConfigConfigAtRecipient ==
ASSUME TypeOK,
       NEW u \in Server,
       NEW v \in Server,
       SendConfig(u, v)
PROVE config'[v] = config[u]
BY DEF SendConfig, TypeOK

LEMMA SendConfigConfigOutsideRecipient ==
ASSUME TypeOK,
       NEW u \in Server,
       NEW v \in Server,
       SendConfig(u, v)
PROVE \A t \in Server : t # v => config'[t] = config[t]
BY DEF SendConfig, TypeOK

LEMMA SendConfigMakesRecipientNewerOrEqual ==
ASSUME TypeOK,
       NEW u \in Server,
       NEW v \in Server,
       SendConfig(u, v)
PROVE IsNewerOrEqualConfig(u, v)
BY DEF SendConfig, IsNewerOrEqualConfig, IsNewerConfig, NewerOrEqualConfig, NewerConfig, CV, TypeOK

LEMMA SendConfigPreservesIsNewerOrEqualOutsideRecipient ==
ASSUME TypeOK,
       NEW u \in Server,
       NEW v \in Server,
       NEW s \in Server,
       NEW t \in Server,
       SendConfig(u, v),
       s # v,
       t # v,
       IsNewerOrEqualConfig(t, s)
PROVE IsNewerOrEqualConfig(t, s)'
BY SendConfigConfigTermOutsideRecipient, SendConfigConfigVersionOutsideRecipient
   DEF SendConfig, IsNewerOrEqualConfig, IsNewerConfig, NewerOrEqualConfig, NewerConfig, CV, TypeOK

LEMMA SendConfigLiftsRecipientWitnessToUnchangedNode ==
ASSUME TypeOK,
       NEW u \in Server,
       NEW v \in Server,
       NEW s \in Server,
       SendConfig(u, v),
       s # v,
       IsNewerOrEqualConfig(v, s)
PROVE IsNewerOrEqualConfig(v, s)'
PROOF
  <1>1. IsNewerOrEqualConfig(u, v) BY SendConfigMakesRecipientNewerOrEqual
  <1>2. IsNewerOrEqualConfig(u, s) BY <1>1, NewerOrEqualConfigTransitivity DEF TypeOK
  <1>3. configTerm'[v] = configTerm[u] BY SendConfigConfigTermAtRecipient
  <1>4. configVersion'[v] = configVersion[u] BY SendConfigConfigVersionAtRecipient
  <1>5. \A x \in Server : x # v => configTerm'[x] = configTerm[x]
    BY SendConfigConfigTermOutsideRecipient
  <1>6. \A x \in Server : x # v => configVersion'[x] = configVersion[x]
    BY SendConfigConfigVersionOutsideRecipient
  <1>7. configTerm'[s] = configTerm[s] BY <1>5, s # v
  <1>8. configVersion'[s] = configVersion[s] BY <1>6, s # v
  <1>. QED BY <1>2, <1>3, <1>4, <1>7, <1>8
    DEF IsNewerOrEqualConfig, IsNewerConfig, NewerOrEqualConfig, NewerConfig, CV, TypeOK

LEMMA SendConfigPreservesConfigDisabledOutsideRecipient ==
ASSUME TypeOK,
       NEW u \in Server,
       NEW v \in Server,
       NEW t \in Server,
       SendConfig(u, v),
       t # v,
       ConfigDisabled(t)
PROVE ConfigDisabled(t)'
PROOF
  <1>1. \A Q \in Quorums(config[t])' : \E m \in Q : NewerConfig(CV(m)', CV(t)')
    <2>1. TAKE Q \in Quorums(config[t])'
    <2>2. config'[t] = config[t] BY t # v, SendConfigConfigOutsideRecipient
    <2>3. Q \in Quorums(config[t]) BY <2>1, <2>2
    <2>4. PICK n \in Q : NewerConfig(CV(n), CV(t)) BY <2>3 DEF ConfigDisabled
    <2>5. \A s \in Server : s # v => CV(s)' = CV(s)
      BY SendConfigImpliesNewerOrEqualConfig
    <2>6. CV(t)' = CV(t) BY <2>5, t # v
    <2>7. CASE n = v
      <3>1. NewerOrEqualConfig(CV(v)', CV(v)) BY SendConfigCVMonotoneAt
      <3>2. SendConfigAction BY DEF SendConfigAction
      <3>3. TypeOK' BY TypeOK, <3>2, TypeOKAndNext
      <3>4. NewerConfig(CV(v)', CV(t))
        BY <2>4, <2>7, <3>1, <3>3, NewerConfigMonotoneLeft
      <3>5. NewerConfig(CV(v)', CV(t)') BY <3>4, <2>6 DEF NewerConfig
      <3>. QED BY <2>4, <2>7, <3>5
    <2>8. CASE n # v
      <3>1. n \in Server BY <2>3, <2>4 DEF Quorums, TypeOK
      <3>2. CV(n)' = CV(n) BY <2>5, <2>8, <3>1
      <3>3. NewerConfig(CV(n)', CV(t)') BY <2>4, <3>2, <2>6 DEF NewerConfig, CV
      <3>. QED BY <2>4, <3>3
    <2>. QED BY <2>7, <2>8
  <1>. QED BY <1>1 DEF ConfigDisabled, CV

LEMMA SendConfigCopiesDisabledConfig ==
ASSUME TypeOK,
       NEW u \in Server,
       NEW v \in Server,
       SendConfig(u, v),
       ConfigDisabled(u)
PROVE ConfigDisabled(v)'
PROOF
  <1>1. \A Q \in Quorums(config[v])' : \E m \in Q : NewerConfig(CV(m)', CV(v)')
    <2>1. TAKE Q \in Quorums(config[v])'
    <2>2. config'[v] = config[u] BY SendConfigConfigAtRecipient
    <2>3. Q \in Quorums(config[u]) BY <2>1, <2>2
    <2>4. PICK n \in Q : NewerConfig(CV(n), CV(u)) BY <2>3 DEF ConfigDisabled
    <2>4a. n \in Server BY <2>3, <2>4 DEF Quorums, TypeOK
    <2>5. NewerOrEqualConfig(CV(n)', CV(n)) BY <2>4a, SendConfigCVMonotoneAt
    <2>5a. SendConfigAction BY DEF SendConfigAction
    <2>5b. TypeOK' BY TypeOK, <2>5a, TypeOKAndNext
    <2>6. NewerConfig(CV(n)', CV(u))
      <3>1. n \in Server BY <2>4a
      <3>2. u \in Server OBVIOUS
      <3>. QED BY TypeOK, <2>4, <2>5, <2>5b, <3>1, <3>2, NewerConfigMonotoneLeft
    <2>7. configTerm'[v] = configTerm[u] BY SendConfigConfigTermAtRecipient
    <2>8. configVersion'[v] = configVersion[u] BY SendConfigConfigVersionAtRecipient
    <2>9. CV(v)' = CV(u) BY <2>7, <2>8 DEF CV
    <2>10. NewerConfig(CV(n)', CV(v)') BY <2>6, <2>9 DEF NewerConfig, CV, TypeOK
    <2>. QED BY <2>4, <2>10
  <1>. QED BY <1>1 DEF ConfigDisabled, CV

LEMMA BecomeLeaderPreservesConfigDisabledOutsideLeader ==
ASSUME IndAuto,
       NEW p \in Server,
       NEW Q \in Quorums(config[p]),
       NEW t \in Server,
       BecomeLeader(p, Q),
       t # p,
       ConfigDisabled(t)
PROVE ConfigDisabled(t)'
PROOF
  <1>0. TypeOK BY DEF IndAuto
  <1>1. \A R \in Quorums(config[t])' : \E m \in R : NewerConfig(CV(m)', CV(t)')
    <2>1. TAKE R \in Quorums(config[t])'
    <2>2. R \in Quorums(config[t]) BY <2>1 DEF BecomeLeader, Quorums, TypeOK
    <2>3. PICK n \in R : NewerConfig(CV(n), CV(t)) BY <2>2 DEF ConfigDisabled
    <2>4. n \in Server BY <2>2, <2>3, <1>0 DEF Quorums, TypeOK
    <2>5. CASE n = p
      <3>1. p \in R BY <2>3, <2>5
      <3>2. configTerm'[p] = currentTerm[p] + 1 BY <1>0, BecomeLeaderConfigTermAtPrimary
      <3>3. currentTerm[p] >= configTerm[t]
        <4>1. PICK u \in config[t] : currentTerm[u] >= configTerm[t] BY StrConj5Witness
        <4>2. u \in Server BY <4>1 DEF IndAuto, TypeOK
        <4>3. currentTerm[p] >= currentTerm[u]
          <5>1. \A Q_0 \in QuorumsAt(p) : \E m \in Q_0 : currentTerm[m] >= currentTerm[u] \/ IsNewerConfig(m, p)
            BY <4>2 DEF IndAuto, StrConj_10
          <5>2. Q \in QuorumsAt(p) BY DEF QuorumsAt
          <5>3. PICK m \in Q : currentTerm[m] >= currentTerm[u] \/ IsNewerConfig(m, p) BY <5>1, <5>2
          <5>4. IsNewerOrEqualConfig(p, m) BY <5>3 DEF BecomeLeader, CanVoteForConfig, Quorums
          <5>5. ~IsNewerConfig(m, p)
            <6>1. m \in Server BY <5>3 DEF Quorums, QuorumsAt, IndAuto, TypeOK
            <6>2. ASSUME /\ configTerm[p] = configTerm[m]
                          /\ configVersion[p] = configVersion[m]
                  PROVE ~IsNewerConfig(m, p)
              <7>1. /\ configTerm[m] = configTerm[p]
                    /\ configVersion[m] = configVersion[p]
                BY <6>2
              <7>. QED BY <6>1, <7>1, EqualConfigNotNewer
            <6>3. ASSUME IsNewerConfig(p, m)
                  PROVE ~IsNewerConfig(m, p)
              <7>1. NewerConfig(CV(p), CV(m)) BY <6>3 DEF IsNewerConfig, NewerConfig, CV
              <7>2. CV(p) \in [1..2 -> Nat] /\ CV(m) \in [1..2 -> Nat] BY <1>0, <6>1 DEF CV, TypeOK
              <7>3. ~NewerConfig(CV(m), CV(p)) BY <7>1, <7>2, NewerConfigAsymmetricRaw
              <7>. QED BY <7>3 DEF IsNewerConfig, NewerConfig, CV
            <6>. QED BY <5>4, <6>2, <6>3 DEF IsNewerOrEqualConfig
          <5>6. currentTerm[m] >= currentTerm[u] BY <5>3, <5>5, Z3
          <5>7. currentTerm[p] >= currentTerm[m]
            BY <5>3 DEF BecomeLeader, CanVoteForConfig, Quorums, IndAuto, TypeOK
          <5>8. m \in Server BY <5>3 DEF Quorums, QuorumsAt, IndAuto, TypeOK
          <5>9. currentTerm[p] \in Nat /\ currentTerm[m] \in Nat /\ currentTerm[u] \in Nat
            BY <1>0, <4>2, <5>8 DEF IndAuto, TypeOK
          <5>. QED BY <5>6, <5>7, <5>9, Z3
        <4>5. currentTerm[p] \in Nat /\ currentTerm[u] \in Nat /\ configTerm[t] \in Nat
          BY <1>0, <4>2 DEF IndAuto, TypeOK
        <4>. QED BY <4>1, <4>3, <4>5, Z3
      <3>4. currentTerm[p] \in Nat /\ configTerm[t] \in Nat BY <1>0 DEF TypeOK
      <3>5. configTerm'[p] > configTerm[t] BY <3>2, <3>3, <3>4, Z3
      <3>6. configTerm'[t] = configTerm[t]
        BY <1>0, <2>5, BecomeLeaderConfigTermUnchangedAt
      <3>7. configVersion'[p] = configVersion[p] BY DEF BecomeLeader
      <3>8. configVersion'[t] = configVersion[t] BY DEF BecomeLeader
      <3>9. NewerConfig(CV(p)', CV(t)') BY <3>5, <3>6, <3>7, <3>8 DEF NewerConfig, CV
      <3>10. WITNESS p \in R
      <3>. QED BY <3>1, <3>9
    <2>6. CASE n # p
      <3>1. CV(n)' = CV(n) BY <1>0, <2>4, <2>6, BecomeLeaderCVUnchangedAt
      <3>2. CV(t)' = CV(t) BY <1>0, t # p, BecomeLeaderCVUnchangedAt
      <3>3. NewerConfig(CV(n)', CV(t)') BY <2>3, <3>1, <3>2 DEF NewerConfig, CV
      <3>4. WITNESS n \in R
      <3>. QED BY <2>3, <3>3
    <2>. QED BY <2>5, <2>6
  <1>. QED BY <1>1 DEF ConfigDisabled, CV

LEMMA ReconfigImpliesNewerOrEqualConfig ==
ASSUME IndAuto,
       NEW s \in Server,
       NEW newConfig \in SUBSET Server,
       Reconfig(s, newConfig)
PROVE /\ NewerConfig(CV(s)', CV(s))
      /\ \A t \in Server : t # s => CV(t)' = CV(t)
      /\ \A t \in Server : NewerOrEqualConfig(CV(t)', CV(t))
PROOF
  <1>1. NewerConfig(CV(s)', CV(s))
    <2>1. configVersion' = [configVersion EXCEPT ![s] = configVersion[s] + 1]
      BY DEF Reconfig
    <2>2. TypeOK BY DEF IndAuto
    <2>3. configVersion \in [Server -> Nat] BY <2>2 DEF TypeOK
    <2>4. s \in DOMAIN configVersion BY <2>3
    <2>5. [configVersion EXCEPT ![s] = configVersion[s] + 1][s] = configVersion[s] + 1
      BY <2>4, ExceptAtSame
    <2>6. configVersion'[s] = configVersion[s] + 1 BY <2>1, <2>5
    <2>7. configTerm'[s] = configTerm[s] BY ReconfigImpliesConfigTermUnchanged
    <2>8. configVersion[s] \in Nat BY <2>2 DEF TypeOK
    <2>9. configVersion[s] + 1 > configVersion[s] BY <2>8, Z3
    <2>. QED BY <2>6, <2>7, <2>9 DEF NewerConfig, CV
  <1>2. \A t \in Server : t # s => CV(t)' = CV(t)
    <2>1. TAKE t \in Server
    <2>2. SUFFICES ASSUME t # s PROVE CV(t)' = CV(t) OBVIOUS
    <2>3. configVersion'[t] = configVersion[t] BY <2>2, ReconfigFacts
    <2>4. configTerm'[t] = configTerm[t] BY <2>2, ReconfigFacts
    <2>. QED BY <2>3, <2>4 DEF CV
  <1>3. \A t \in Server : NewerOrEqualConfig(CV(t)', CV(t))
    <2>1. TAKE t \in Server
    <2>2. CASE t = s
      <3>. QED BY <1>1, <2>2 DEF NewerOrEqualConfig
    <2>3. CASE t # s
      <3>1. CV(t)' = CV(t) BY <1>2, <2>3
      <3>. QED BY <3>1 DEF NewerOrEqualConfig
    <2>. QED BY <2>2, <2>3
  <1>. QED BY <1>1, <1>2, <1>3

LEMMA ConfigsIncreaseMonotonically ==
ASSUME IndAuto, Next
PROVE \A s \in Server : NewerOrEqualConfig(CV(s)', CV(s))
PROOF
  <1>1. CASE ReconfigAction
    <2>1. PICK s \in Server, newConfig \in SUBSET Server : Reconfig(s, newConfig) BY <1>1 DEF ReconfigAction
    <2>. QED BY <2>1, ReconfigImpliesNewerOrEqualConfig
  <1>2. CASE SendConfigAction
    <2>1. PICK s, t \in Server : SendConfig(s, t) BY <1>2 DEF SendConfigAction
    <2>2. TypeOK BY DEF IndAuto
    <2>3. /\ NewerConfig(CV(t)', CV(t))
           /\ \A u \in Server : u # t => CV(u)' = CV(u)
           /\ \A u \in Server : NewerOrEqualConfig(CV(u)', CV(u))
      BY <2>1, <2>2, SendConfigImpliesNewerOrEqualConfig
    <2>4. TAKE u \in Server
    <2>5. CASE u = t
      <3>. QED BY <2>3, <2>5 DEF NewerOrEqualConfig
    <2>6. CASE u # t
      <3>1. CV(u)' = CV(u) BY <2>3, <2>6
      <3>. QED BY <3>1 DEF NewerOrEqualConfig
    <2>. QED BY <2>4, <2>5, <2>6
  <1>3. CASE BecomeLeaderAction
    <2>1. PICK s \in Server : \E Q \in Quorums(config[s]) : BecomeLeader(s, Q) BY <1>3 DEF BecomeLeaderAction
    <2>2. PICK Q \in Quorums(config[s]) : BecomeLeader(s, Q) BY <2>1
    <2>3. \A t \in Server : t # s => CV(t)' = CV(t)
      <3>1. TAKE t \in Server
      <3>2. SUFFICES ASSUME t # s PROVE CV(t)' = CV(t) OBVIOUS
      <3>3. TypeOK BY DEF IndAuto
      <3>. QED BY <3>1, <3>2, <3>3, <2>2, BecomeLeaderCVUnchangedAt
    <2>4. NewerConfig(CV(s)', CV(s))
      <3>1. currentTerm[s] >= configTerm[s]
        BY <2>1, <2>2, ElectedLeadersCurrentTermGreaterThanConfigTerms DEF IndAuto
      <3>2. TypeOK BY DEF IndAuto
      <3>3. configTerm'[s] = currentTerm[s] + 1
        BY <2>1, <2>2, <3>2, BecomeLeaderConfigTermAtPrimary
      <3>4. currentTerm[s] \in Nat /\ configTerm[s] \in Nat BY <2>1, <3>2 DEF TypeOK
      <3>5. configTerm'[s] > configTerm[s] BY <3>1, <3>3, <3>4, Z3
      <3>6. configVersion'[s] = configVersion[s] BY <2>2 DEF BecomeLeader
      <3>. QED BY <3>5, <3>6 DEF NewerConfig, CV, TypeOK
    <2>5. \A t \in Server : NewerOrEqualConfig(CV(t)', CV(t))
      <3>1. TAKE t \in Server
      <3>2. CASE t = s
        <4>. QED BY <2>4, <3>2 DEF NewerOrEqualConfig
      <3>3. CASE t # s
        <4>1. CV(t)' = CV(t) BY <2>3, <3>3
        <4>. QED BY <4>1 DEF NewerOrEqualConfig
      <3>. QED BY <3>2, <3>3
    <2>. QED BY <2>5
  <1>4. CASE UpdateTermsAction
    <2>1. PICK u, v \in Server : UpdateTerms(u, v) BY <1>4 DEF UpdateTermsAction
    <2>2. TAKE s \in Server
    <2>3. configTerm'[s] = configTerm[s] BY <2>1, UpdateTermsConfigTermUnchangedAt
    <2>4. configVersion'[s] = configVersion[s] BY <2>1, UpdateTermsConfigVersionUnchangedAt
    <2>5. CV(s)' = CV(s) BY <2>3, <2>4 DEF CV
    <2>. QED BY <2>2, <2>5 DEF NewerOrEqualConfig
  <1>. QED BY <1>1, <1>2, <1>3, <1>4 DEF Next

LEMMA NewerOrEqualConfigTransitivityAndNext ==
ASSUME TypeOK, Next,
       NEW s \in Server,
       NEW t \in Server,
       NEW u \in Server,
       NewerOrEqualConfig(CV(s)', CV(t)'),
       NewerOrEqualConfig(CV(t)', CV(u))
PROVE NewerOrEqualConfig(CV(s)', CV(u))
PROOF
  <1>1. ReconfigAction \/ SendConfigAction \/ BecomeLeaderAction \/ UpdateTermsAction
    BY DEF Next
  <1>2. TypeOK' BY TypeOK, <1>1, TypeOKAndNext
  <1>. QED BY <1>2 DEF NewerOrEqualConfig, NewerConfig, CV, TypeOK

LEMMA NewerIsNotSymmetricAndNext ==
ASSUME TypeOK, Next,
       NEW s \in Server,
       NEW t \in Server
PROVE /\ IsNewerConfig(s, t)' <=> ~IsNewerOrEqualConfig(t, s)'
      /\ NewerConfig(CV(s), CV(t))' <=> ~NewerOrEqualConfig(CV(t), CV(s))'
PROOF
  <1>1. ReconfigAction \/ SendConfigAction \/ BecomeLeaderAction \/ UpdateTermsAction
    BY DEF Next
  <1>2. TypeOK' BY TypeOK, <1>1, TypeOKAndNext
  <1>. QED BY <1>2 DEF IsNewerConfig, IsNewerOrEqualConfig, NewerConfig, NewerOrEqualConfig, CV, TypeOK

LEMMA BecomeLeaderActiveConfigSetIdentical ==
ASSUME IndAuto, Next,
       NEW p \in Server,
       \E Q \in Quorums(config[p]) : BecomeLeader(p, Q)
PROVE \A s \in ActiveConfigSet' : s \in ActiveConfigSet
PROOF
  <1>p. PICK pQ \in Quorums(config[p]) : BecomeLeader(p, pQ) OBVIOUS
  <1>ok. TypeOK BY DEF IndAuto
  <1>. TAKE s \in ActiveConfigSet'
  <1>. CASE s # p
    <2>1. PICK Q \in Quorums(config[s])' : \A q \in Q : ~NewerConfig(CV(q), CV(s))' BY <1>p DEF ActiveConfigSet, ConfigDisabled
    <2>2. s \in Server BY DEF ActiveConfigSet
    <2>3. config'[s] = config[s] BY <1>p, <2>2, BecomeLeaderConfigUnchangedAt
    <2>4. Q \in Quorums(config[s]) BY <2>1, <2>3 DEF Quorums
    <2>5. Q \in SUBSET Server BY <1>ok, <2>2, <2>4 DEF Quorums, TypeOK
    <2>6. s \in Server /\ Q \in SUBSET Server BY <2>2, <2>5
    <2>7. \A q \in Q : NewerOrEqualConfig(CV(s), CV(q))' BY <1>ok, <2>1, <2>6, NewerIsNotSymmetricAndNext
    <2>8. \A q \in Q : NewerOrEqualConfig(CV(q)', CV(q)) BY <2>6, ConfigsIncreaseMonotonically
    <2>9. \A q \in Q : NewerOrEqualConfig(CV(s)', CV(q)) BY <1>ok, <2>6, <2>7, <2>8, NewerOrEqualConfigTransitivityAndNext
    <2>10. CV(s)' = CV(s) BY <1>ok, <1>p, <2>2, s # p, BecomeLeaderCVUnchangedAt
    <2>11. \A q \in Q : NewerOrEqualConfig(CV(s), CV(q)) BY <2>9, <2>10
    <2>12. \A q \in Q : ~NewerConfig(CV(q), CV(s)) BY <1>ok, <2>6, <2>11, NewerIsNotSymmetric
    <2>. QED BY <2>12, <2>4 DEF ActiveConfigSet, ConfigDisabled
  <1>. CASE s = p BY <1>ok, <1>p, ElectedLeadersInActiveConfigSet
  <1>. QED OBVIOUS

LEMMA SendConfigActiveConfigSetIdenticalExceptRecipient ==
ASSUME IndAuto, Next,
       NEW u \in Server,
       NEW v \in Server,
       SendConfig(u, v)
PROVE \A n \in ActiveConfigSet' : n # v => n \in ActiveConfigSet
PROOF
  <1>ok. TypeOK BY DEF IndAuto
  <1>1. TAKE n \in ActiveConfigSet'
  <1>. SUFFICES ASSUME n # v PROVE n \in ActiveConfigSet BY <1>1
  <1>2. PICK Q \in Quorums(config[n])' : \A q \in Q : ~NewerConfig(CV(q), CV(n))' BY <1>1 DEF ActiveConfigSet, ConfigDisabled
  <1>3. ReconfigAction \/ SendConfigAction \/ BecomeLeaderAction \/ UpdateTermsAction
    BY DEF Next
  <1>4. TypeOK' BY <1>ok, <1>3, TypeOKAndNext
  <1>5. n \in Server BY <1>1 DEF ActiveConfigSet
  <1>6. config'[n] = config[n] BY <1>ok, <1>5, n # v, SendConfigConfigOutsideRecipient
  <1>7. Q \in Quorums(config[n]) BY <1>2, <1>6
  <1>8. Q \in SUBSET Server BY <1>ok, <1>5, <1>7, QuorumsAreServerSubsets
  <1>9. n \in Server /\ Q \in SUBSET Server BY <1>5, <1>8
  <1>10. \A q \in Q : NewerOrEqualConfig(CV(n), CV(q))' BY <1>ok, <1>2, <1>9, NewerIsNotSymmetricAndNext
  <1>11. \A q \in Q : NewerOrEqualConfig(CV(q)', CV(q)) BY <1>ok, <1>9, SendConfigImpliesNewerOrEqualConfig
  <1>12. \A q \in Q : NewerOrEqualConfig(CV(n)', CV(q)) BY <1>ok, <1>9, <1>10, <1>11, NewerOrEqualConfigTransitivityAndNext
  <1>13. CV(n)' = CV(n) BY <1>ok, <1>5, n # v, SendConfigImpliesNewerOrEqualConfig
  <1>14. \A q \in Q : NewerOrEqualConfig(CV(n), CV(q)) BY <1>12, <1>13
  <1>15. \A q \in Q : ~NewerConfig(CV(q), CV(n)) BY <1>ok, <1>9, <1>14, NewerIsNotSymmetric
  <1>. QED BY <1>7, <1>15 DEF ActiveConfigSet, ConfigDisabled

LEMMA QuorumsIdentical ==
ASSUME TypeOK
PROVE \A s \in Server :
        /\ Quorums(config[s]) = Quorums(config[s])
        /\ Quorums(config[s]) = Quorums(config[s])
BY ServerIsFinite DEF TypeOK, Quorums, Cardinality

LEMMA ReconfigImpliesInActiveConfigSet ==
ASSUME TypeOK,
       NEW s \in Server,
       NEW newConfig \in SUBSET Server,
       Reconfig(s, newConfig)
PROVE s \in ActiveConfigSet
PROOF
  <1>1. \E Q \in Quorums(config[s]) : \A q \in Q : CV(s) = CV(q)
    BY QuorumsIdentical DEF Reconfig, ConfigIsCommitted, Quorums, CV, QuorumsAt
  <1>. QED BY <1>1 DEF ActiveConfigSet, ConfigDisabled, NewerOrEqualConfig, NewerConfig, CV, Reconfig, TypeOK

LEMMA ReconfigImpliesCurrentTermGreaterThanCurrentTerms ==
ASSUME IndAuto,
       NEW s \in Server,
       NEW newConfig \in SUBSET Server,
       Reconfig(s, newConfig)
PROVE \A t \in Server : currentTerm[s] >= currentTerm[t]
PROOF
  <1>1. s \in ActiveConfigSet BY ReconfigImpliesInActiveConfigSet DEF IndAuto
  <1>. TAKE t \in Server
  <1>2. PICK Q \in QuorumsAt(s) :
          \A n \in Q :
            /\ currentTerm[n] = currentTerm[s]
            /\ configVersion[n] = configVersion[s]
            /\ configTerm[n] = configTerm[s]
        BY DEF Reconfig, ConfigIsCommitted, QuorumsAt
  <1>3. PICK n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <1>1, <1>2 DEF IndAuto, StrConj_10, ActiveConfigSet, ConfigDisabled
  <1>4. currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <1>3
  <1>5. ~IsNewerConfig(n, s)
    <2>1. TypeOK BY DEF IndAuto
    <2>2. n \in Server BY <1>2, <1>3, <2>1 DEF Quorums, QuorumsAt, TypeOK
    <2>3. /\ configTerm[n] = configTerm[s]
          /\ configVersion[n] = configVersion[s]
      BY <1>2
    <2>. QED BY <2>2, <2>3, EqualConfigNotNewer
  <1>6. currentTerm[n] >= currentTerm[t] BY <1>4, <1>5, Z3
  <1>7. currentTerm[s] = currentTerm[n] BY <1>2
  <1>. QED BY <1>6, <1>7, Z3

LEMMA ReconfigImpliesCurrentTermGreaterThanConfigTerms ==
ASSUME IndAuto,
       NEW s \in Server,
       NEW newConfig \in SUBSET Server,
       Reconfig(s, newConfig)
PROVE \A t \in Server : currentTerm[s] >= configTerm[t]
PROOF
  <1>. TAKE t \in Server
  <1>1. PICK u \in config[t] : currentTerm[u] >= configTerm[t] BY StrConj5Witness
  <1>2. currentTerm[u] >= configTerm[t] BY <1>1
  <1>3. u \in Server BY <1>1 DEF IndAuto, TypeOK
  <1>4. \A x \in Server : currentTerm[s] >= currentTerm[x]
    BY ReconfigImpliesCurrentTermGreaterThanCurrentTerms DEF IndAuto
  <1>5. currentTerm[s] >= currentTerm[u] BY <1>3, <1>4
  <1>6. currentTerm[s] \in Nat /\ currentTerm[u] \in Nat /\ configTerm[t] \in Nat
    BY <1>3 DEF IndAuto, TypeOK
  <1>7. currentTerm[s] >= configTerm[t] BY <1>2, <1>5, <1>6, Z3
  <1>. QED BY <1>7

LEMMA ReconfigImpliesSameActiveConfigSet ==
ASSUME IndAuto,
       NEW p \in Server,
       NEW newConfig \in SUBSET Server,
       Reconfig(p, newConfig)
PROVE \A n \in ActiveConfigSet' : n \in ActiveConfigSet
PROOF
  <1>ok. TypeOK BY DEF IndAuto
  <1>1. TAKE n \in ActiveConfigSet'
  <1>n. n \in Server BY <1>1 DEF ActiveConfigSet, ConfigDisabled, Quorums
  <1>2. PICK Q \in Quorums(config[n])' : \A q \in Q : ~NewerConfig(CV(q), CV(n))' BY <1>1 DEF ActiveConfigSet, ConfigDisabled
  <1>. CASE n = p
    <2>1. \E nQ \in Quorums(config[n]) : \A q \in nQ : CV(n) = CV(q) BY <1>ok, QuorumsIdentical DEF Reconfig, ConfigIsCommitted, Quorums, CV, QuorumsAt
    <2>. QED BY <1>ok, <2>1 DEF ActiveConfigSet, ConfigDisabled, NewerOrEqualConfig, NewerConfig, CV, Reconfig, TypeOK
  <1>. CASE n # p
    <2>1. Q \in Quorums(config[n])
      <3>1. config' = [config EXCEPT ![p] = newConfig] BY DEF Reconfig
      <3>2. config \in [Server -> SUBSET Server] BY <1>ok DEF TypeOK
      <3>3. p \in DOMAIN config BY <3>2
      <3>4. n \in DOMAIN config BY <1>n, <3>2
      <3>5. [config EXCEPT ![p] = newConfig][n] = config[n]
        BY <3>3, <3>4, n # p, ExceptAtOther
      <3>6. config'[n] = config[n] BY <3>1, <3>5
      <3>. QED BY <1>2, <3>6 DEF Quorums
    <2>2. n \in Server BY <1>n
    <2>3. Q \in SUBSET Server BY <1>ok, <2>1, <2>2, QuorumsAreServerSubsets
    <2>4. \A q \in Q : NewerOrEqualConfig(CV(n), CV(q))'
      <3>1. ReconfigAction BY DEF ReconfigAction
      <3>2. Next BY <3>1 DEF Next
      <3>3. TAKE q \in Q
      <3>4. q \in Server BY <2>3, <3>3
      <3>5. ~NewerConfig(CV(q), CV(n))' BY <1>2, <3>3
      <3>. QED BY <1>ok, <2>2, <3>2, <3>4, <3>5, NewerIsNotSymmetricAndNext
    <2>5. \A q \in Q : NewerOrEqualConfig(CV(q)', CV(q))
      <3>1. ReconfigAction BY DEF ReconfigAction
      <3>2. Next BY <3>1 DEF Next
      <3>3. TAKE q \in Q
      <3>4. q \in Server BY <2>3, <3>3
      <3>. QED BY <1>ok, <3>2, <3>4, ConfigsIncreaseMonotonically
    <2>6. CV(n)' = CV(n) BY <1>2, <1>n, ReconfigCVUnchangedAt
    <2>7. \A q \in Q : NewerOrEqualConfig(CV(n), CV(q))
      <3>1. TAKE q \in Q
      <3>2. NewerOrEqualConfig(CV(n), CV(q))' BY <2>4, <3>1
      <3>3. NewerOrEqualConfig(CV(q)', CV(q)) BY <2>5, <3>1
      <3>4. ReconfigAction BY DEF ReconfigAction
      <3>5. Next BY <3>4 DEF Next
      <3>6. q \in Server BY <2>3, <3>1
      <3>7. NewerOrEqualConfig(CV(n)', CV(q))
        BY <1>ok, <3>5, <2>2, <3>6, <3>2, <3>3, NewerOrEqualConfigTransitivityAndNext
      <3>. QED BY <2>6, <3>7 DEF NewerOrEqualConfig, CV
    <2>8. \A q \in Q : ~NewerConfig(CV(q), CV(n))
      BY <1>ok, <2>2, <2>3, <2>7, NewerIsNotSymmetric
    <2>. QED BY <2>1, <2>8 DEF ActiveConfigSet, ConfigDisabled
  <1>. QED OBVIOUS

LEMMA NewerOrEqualConfigWithSameTermImpliesGreaterOrEqualVersion ==
ASSUME TypeOK,
       NEW s \in Server,
       NEW t \in Server,
       NewerOrEqualConfig(CV(s), CV(t)),
       configTerm[s] = configTerm[t]
PROVE configVersion[s] >= configVersion[t]
PROOF
  <1>1. CASE CV(s) = CV(t) BY <1>1 DEF NewerOrEqualConfig, CV, TypeOK
  <1>2. CASE CV(s) # CV(t) BY <1>2 DEF NewerOrEqualConfig, NewerConfig, CV, TypeOK
  <1>. QED BY <1>1, <1>2

LEMMA NewerOrEqualImpliesConfigTermGreaterThanOrEqual ==
ASSUME TypeOK,
       NEW s \in Server,
       NEW t \in Server,
       NewerOrEqualConfig(CV(s), CV(t))
PROVE configTerm[s] >= configTerm[t]
PROOF BY DEF NewerOrEqualConfig, NewerConfig, CV, TypeOK

LEMMA ReconfigImpliesActiveConfigSetHaveSameConfig ==
ASSUME IndAuto,
       NEW p \in Server,
       NEW newConfig \in SUBSET Server,
       Reconfig(p, newConfig)
PROVE \A s \in ActiveConfigSet' : config[s] = config[p]
PROOF
  <1>ok. TypeOK BY DEF IndAuto
  <1>. TAKE s \in ActiveConfigSet'
  <1>. s \in ActiveConfigSet BY ReconfigImpliesSameActiveConfigSet
  <1>. s \in Server BY DEF ActiveConfigSet, ConfigDisabled
  <1>1. PICK Q \in Quorums(config[s]) : \A n \in Q : ~NewerConfig(CV(n), CV(s)) BY DEF ActiveConfigSet, ConfigDisabled
  <1>2. PICK pQ \in Quorums(config[p]) : \A q \in pQ : CV(q) = CV(p) BY <1>ok, QuorumsIdentical DEF Reconfig, ConfigIsCommitted, CV, TypeOK, QuorumsAt
  <1>3. PICK q \in pQ : ~NewerConfig(CV(q), CV(s)) BY <1>1, <1>2, ReconfigImpliesInActiveConfigSet DEF IndAuto, StrConj_8, QuorumsOverlap, ActiveConfigSet
  <1>4. NewerOrEqualConfig(CV(s), CV(q)) BY <1>ok, <1>2, <1>3, NewerIsNotSymmetric DEF Quorums, TypeOK
  <1>5. configTerm[p] = configTerm[s]
    <2>1. currentTerm[p] >= configTerm[s] BY ReconfigImpliesCurrentTermGreaterThanConfigTerms
    <2>2. configTerm[p] = currentTerm[p] BY DEF Reconfig, ConfigIsCommitted
    <2>3. configTerm[s] >= configTerm[q] BY <1>ok, <1>4, NewerOrEqualImpliesConfigTermGreaterThanOrEqual DEF Quorums, TypeOK
    <2>4. configTerm[q] = configTerm[p] BY <1>ok, <1>2 DEF CV, Quorums, TypeOK
    <2>5. configTerm[p] >= configTerm[s] BY <2>1, <2>2, Z3
    <2>6. configTerm[s] >= configTerm[p] BY <2>3, <2>4, Z3
    <2>7. configTerm[p] \in Nat /\ configTerm[s] \in Nat BY <1>ok DEF TypeOK
    <2>. QED BY <2>5, <2>6, <2>7, Z3
  <1>6. configVersion[p] = configVersion[s]
    <2>1. configVersion[p] >= configVersion[s] BY <1>ok, <1>5 DEF Reconfig, IndAuto, TypeOK, StrConj_13
    <2>2. configVersion[s] >= configVersion[q] BY <1>ok, <1>2, <1>3, <1>4, <1>5, NewerOrEqualConfigWithSameTermImpliesGreaterOrEqualVersion DEF Quorums, CV, TypeOK
    <2>3. configVersion[q] = configVersion[p] BY <1>ok, <1>2 DEF CV, Quorums, TypeOK
    <2>4. configVersion[s] >= configVersion[p] BY <2>2, <2>3, Z3
    <2>5. configVersion[p] \in Nat /\ configVersion[s] \in Nat BY <1>ok DEF TypeOK
    <2>. QED BY <2>1, <2>4, <2>5, Z3
  <1>. QED BY <1>ok, <1>5, <1>6 DEF IndAuto, StrConj_11, TypeOK

THEOREM Init => IndAuto
PROOF
  <1> SUFFICES ASSUME Init PROVE IndAuto OBVIOUS
  <1> USE InitTermType, ServerIsNonempty, PrimaryAndSecondaryAreDifferent, QuorumsExistForNonEmptySets DEF OnePrimaryPerTerm, ConfigDisabled, NewerConfig, CV, IsNewerConfig
  <1>0. TypeOK BY InitTermType, ServerIsNonempty DEF TypeOK, Init
  <1>1. Safety BY InitTermType, ServerIsNonempty, PrimaryAndSecondaryAreDifferent DEF Safety, OnePrimaryPerTerm, Init
  <1>2. StrConj_0 BY DEF StrConj_0, Init
  <1>7. StrConj_5 BY ServerIsNonempty, QuorumsExistForNonEmptySets DEF StrConj_5, Init
  <1>8. StrConj_6 BY DEF StrConj_6, Init
  <1>10. StrConj_8 BY ConfigQuorumsOverlap DEF StrConj_8, Init
  <1>12. \A s, t \in Server : \A Q \in QuorumsAt(s) : \E n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s)
    <2>1. TAKE s \in Server
    <2>2. TAKE t \in Server
    <2>3. TAKE Q \in QuorumsAt(s)
    <2>4. Q \in Quorums(config[s]) BY <2>3 DEF QuorumsAt
    <2>5. Q # {} BY <1>0, <2>1, <2>4, QuorumsAreNonEmpty
    <2>6. Q \in SUBSET Server BY <1>0, <2>1, <2>4, QuorumsAreServerSubsets
    <2>7. PICK n \in Q : TRUE BY <2>5
    <2>8. n \in Server BY <2>6, <2>7
    <2>9. currentTerm[n] = InitTerm /\ currentTerm[t] = InitTerm BY <2>2, <2>8 DEF Init
    <2>10. currentTerm[n] >= currentTerm[t] BY <2>9, InitTermType, Z3
    <2>11. currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <2>10
    <2>. QED BY <2>7, <2>11 DEF StrConj_10
  <1>13. StrConj_11 BY DEF StrConj_11, Init
  <1>14. StrConj_10 BY <1>12 DEF StrConj_10
  <1>15. StrConj_13 BY DEF StrConj_13, Init
  <1>16. /\ TypeOK
         /\ Safety
         /\ StrConj_0
         /\ StrConj_5
         /\ StrConj_6
         /\ StrConj_8
         /\ StrConj_10
         /\ StrConj_11
         /\ StrConj_13
    BY <1>0, <1>1, <1>2, <1>7, <1>8, <1>10, <1>13, <1>14, <1>15
  <1>. QED BY <1>16 DEF IndAuto

THEOREM IndAuto /\ Next => IndAuto'
PROOF
  <1> SUFFICES ASSUME IndAuto /\ Next PROVE IndAuto' OBVIOUS
  <1> USE InitTermType, ServerIsNonempty, QuorumsExistForNonEmptySets, QuorumsAreNonEmpty, PrimaryAndSecondaryAreDifferent
  <1> USE DEF ReconfigAction, SendConfigAction, BecomeLeaderAction, UpdateTermsAction, IndAuto, UpdateTermsExpr, OnePrimaryPerTerm
  <1>0. TypeOK'
    <2>1. TypeOK /\ (ReconfigAction \/ SendConfigAction \/ BecomeLeaderAction \/ UpdateTermsAction)
      BY DEF IndAuto, Next
    <2>. QED BY <2>1, TypeOKAndNext
  <1>1. Safety'
    <2>ok. TypeOK BY DEF IndAuto
    <2>1. CASE ReconfigAction
      <3>1. PICK p \in Server, newConfig \in SUBSET Server : Reconfig(p, newConfig) BY <2>1
      <3>2. \A s \in Server : state'[s] = state[s] BY <3>1 DEF Reconfig
      <3>3. \A s \in Server : currentTerm'[s] = currentTerm[s] BY <3>1, ReconfigCurrentTermUnchangedAt
      <3>. QED BY <3>2, <3>3 DEF Safety, OnePrimaryPerTerm
    <2>2. CASE SendConfigAction
      <3>1. PICK u, v \in Server : SendConfig(u, v) BY <2>2 DEF SendConfigAction
      <3>2. state' = state BY <3>1 DEF SendConfig
      <3>3. currentTerm' = currentTerm BY <3>1 DEF SendConfig
      <3>. QED BY <3>2, <3>3 DEF Safety, OnePrimaryPerTerm
    <2>3. CASE BecomeLeaderAction
      <3>1. SUFFICES ASSUME TRUE
            PROVE \A s \in Server : state'[s] = Primary =>
                       \A t \in Server : (state'[t] = Primary /\ currentTerm'[s] = currentTerm'[t]) => s = t
            BY DEF Safety, OnePrimaryPerTerm
      <3>2. TAKE s \in Server
      <3>3. SUFFICES ASSUME state'[s] = Primary
            PROVE \A t \in Server : (state'[t] = Primary /\ currentTerm'[s] = currentTerm'[t]) => s = t
            BY <3>1
      <3>4. TAKE t \in Server
      <3>5. SUFFICES ASSUME state'[t] = Primary, currentTerm'[s] = currentTerm'[t], s # t PROVE FALSE BY <3>3
      <3>6. \/ \E Q \in Quorums(config[s]) : BecomeLeader(s, Q) /\ BecomeLeader(s, Q)
            \/ \E Q \in Quorums(config[t]) : BecomeLeader(t, Q) /\ BecomeLeader(t, Q)
        <4>1. SUFFICES ASSUME /\ ~(\E Q \in Quorums(config[s]) : BecomeLeader(s, Q) /\ BecomeLeader(s, Q))
                               /\ ~(\E Q \in Quorums(config[t]) : BecomeLeader(t, Q) /\ BecomeLeader(t, Q))
              PROVE FALSE OBVIOUS
        <4>2. PICK p \in Server : \E Q \in Quorums(config[p]) : BecomeLeader(p, Q) /\ BecomeLeader(p, Q) BY <2>3
        <4>3. PICK Q \in Quorums(config[p]) : BecomeLeader(p, Q) /\ BecomeLeader(p, Q) BY <4>2
        <4>4. currentTerm[s] # currentTerm'[s] \/ currentTerm[t] # currentTerm'[t] BY <2>3, <3>2, <3>3, <3>4, <3>5 DEF BecomeLeader, IndAuto, Safety, OnePrimaryPerTerm, TypeOK
        <4>5. s \in Q \/ t \in Q BY <4>3, <4>4 DEF BecomeLeader, TypeOK
        <4>6. s # p /\ t # p
          <5>1. s # p
            <6>1. SUFFICES ASSUME s = p PROVE FALSE OBVIOUS
            <6>2. \E Q1 \in Quorums(config[s]) : BecomeLeader(s, Q1) /\ BecomeLeader(s, Q1)
              BY <4>2, <6>1
            <6>. QED BY <4>1, <6>2
          <5>2. t # p
            <6>1. SUFFICES ASSUME t = p PROVE FALSE OBVIOUS
            <6>2. \E Q1 \in Quorums(config[t]) : BecomeLeader(t, Q1) /\ BecomeLeader(t, Q1)
              BY <4>2, <6>1
            <6>. QED BY <4>1, <6>2
          <5>. QED BY <5>1, <5>2
        <4>7. state'[s] = Secondary \/ state'[t] = Secondary
          BY <4>2, <4>3, <4>5, <4>6 DEF BecomeLeader, TypeOK
        <4>. QED BY <4>7, <3>3, <3>5, PrimaryAndSecondaryAreDifferent
      <3>. CASE \E Q \in Quorums(config[s]) : BecomeLeader(s, Q)
        <4>1. PICK Q \in Quorums(config[s]) : BecomeLeader(s, Q) OBVIOUS
        <4>2. currentTerm[t] > currentTerm[s]
          <5>1. t \notin Q BY <3>5, <4>1, PrimaryAndSecondaryAreDifferent DEF BecomeLeader
          <5>2. currentTerm'[t] = currentTerm[t]
            BY <4>1, <5>1, BecomeLeaderCurrentTermUnchangedAt
          <5>3. currentTerm'[s] = currentTerm[s] + 1
            BY <4>1, BecomeLeaderCurrentTermAtLeader
          <5>4. currentTerm[t] = currentTerm[s] + 1 BY <3>5, <5>2, <5>3
          <5>5. currentTerm[s] \in Nat BY <2>ok DEF TypeOK
          <5>. QED BY <5>4, <5>5
        <4>3. currentTerm[t] = configTerm[t]
          <5>1. t \notin Q BY <2>ok, <3>5, <4>1, PrimaryAndSecondaryAreDifferent DEF BecomeLeader
          <5>2. state'[t] = state[t] BY <4>1, <5>1 DEF BecomeLeader, TypeOK
          <5>3. state[t] = Primary BY <3>5, <5>2
          <5>. QED BY <5>3 DEF IndAuto, StrConj_6
        <4>4. s \in ActiveConfigSet BY <4>1, ElectedLeadersInActiveConfigSet DEF IndAuto
        <4>5. \E n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <4>4 DEF IndAuto, StrConj_10, ActiveConfigSet, ConfigDisabled, QuorumsAt
        <4>6. \E n \in Q : currentTerm[n] > currentTerm[s]
          <5>1. PICK n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <4>5
          <5>. CASE currentTerm[n] >= currentTerm[t]
            <6>1. t \notin Q BY <3>5, <4>1, PrimaryAndSecondaryAreDifferent DEF BecomeLeader
            <6>2. currentTerm'[t] = currentTerm[t]
              BY <4>1, <6>1, BecomeLeaderCurrentTermUnchangedAt
            <6>3. currentTerm'[s] = currentTerm[s] + 1
              BY <4>1, BecomeLeaderCurrentTermAtLeader
            <6>4. currentTerm[t] = currentTerm[s] + 1 BY <3>5, <6>2, <6>3
            <6>5. Q \in SUBSET Server BY <2>ok, <3>2, <4>1, QuorumsAreServerSubsets
            <6>6. n \in Server BY <5>1, <6>5
            <6>7. currentTerm[n] \in Nat /\ currentTerm[t] \in Nat /\ currentTerm[s] \in Nat
              BY <2>ok, <6>6 DEF TypeOK
            <6>8. currentTerm[n] > currentTerm[s] BY <5>1, <6>4, <6>7, Z3
            <6>. QED BY <6>8
          <5>. CASE IsNewerConfig(n, s)
            <6>1. n \in config[s] BY <4>1, <5>1 DEF Quorums
            <6>2. CanVoteForConfig(n, s, currentTerm[s] + 1)
              BY <4>1, <5>1 DEF BecomeLeader, Quorums
            <6>3. IsNewerOrEqualConfig(s, n) BY <6>2 DEF CanVoteForConfig
            <6>4. n \in Server BY <2>ok, <6>1 DEF Quorums, TypeOK
            <6>5. /\ IsNewerConfig(n, s) <=> ~IsNewerOrEqualConfig(s, n)
                  /\ NewerConfig(CV(n), CV(s)) <=> ~NewerOrEqualConfig(CV(s), CV(n))
              BY <2>ok, <6>4, NewerIsNotSymmetric
            <6>6. ~IsNewerOrEqualConfig(s, n) BY <5>1, <6>5
            <6>. QED BY <6>3, <6>6
          <5>. QED BY <5>1
        <4>. QED BY <2>ok, <4>1, <4>6 DEF BecomeLeader, CanVoteForConfig, Quorums, TypeOK
      <3>. CASE \E Q \in Quorums(config[t]) : BecomeLeader(t, Q)
        <4>1. PICK Q \in Quorums(config[t]) : BecomeLeader(t, Q) OBVIOUS
        <4>2. currentTerm[s] > currentTerm[t]
          <5>1. s \notin Q
            <6>1. SUFFICES ASSUME s \in Q PROVE FALSE OBVIOUS
            <6>2. state'[s] = Secondary BY <4>1, <3>5, <6>1 DEF BecomeLeader
            <6>. QED BY <3>3, <6>2, PrimaryAndSecondaryAreDifferent
          <5>2. currentTerm'[s] = currentTerm[s]
            BY <4>1, <5>1, BecomeLeaderCurrentTermUnchangedAt
          <5>3. currentTerm'[t] = currentTerm[t] + 1
            BY <4>1, BecomeLeaderCurrentTermAtLeader
          <5>4. currentTerm[s] = currentTerm[t] + 1 BY <3>5, <5>2, <5>3
          <5>5. currentTerm[t] \in Nat BY <2>ok DEF TypeOK
          <5>. QED BY <5>4, <5>5
        <4>3. currentTerm[s] = configTerm[s]
          <5>1. s \notin Q
            <6>1. SUFFICES ASSUME s \in Q PROVE FALSE OBVIOUS
            <6>2. state'[s] = Secondary BY <4>1, <3>5, <6>1 DEF BecomeLeader
            <6>. QED BY <3>3, <6>2, PrimaryAndSecondaryAreDifferent
          <5>2. state'[s] = state[s] BY <4>1, <5>1 DEF BecomeLeader, TypeOK
          <5>3. state'[s] = Primary BY <3>3
          <5>4. state[s] = Primary BY <5>2, <5>3
          <5>. QED BY <5>4 DEF IndAuto, StrConj_6
        <4>4. t \in ActiveConfigSet BY <4>1, ElectedLeadersInActiveConfigSet DEF IndAuto
        <4>5. \E n \in Q : currentTerm[n] >= currentTerm[s] \/ IsNewerConfig(n, t) BY <4>4 DEF IndAuto, StrConj_10, ActiveConfigSet, ConfigDisabled, QuorumsAt
        <4>6. \E n \in Q : currentTerm[n] > currentTerm[t]
          <5>1. PICK n \in Q : currentTerm[n] >= currentTerm[s] \/ IsNewerConfig(n, t) BY <4>5
          <5>. CASE currentTerm[n] >= currentTerm[s]
            <6>1. Q \in SUBSET Server BY <2>ok, <4>1, QuorumsAreServerSubsets
            <6>2. n \in Server BY <5>1, <6>1
            <6>3. currentTerm[n] \in Nat /\ currentTerm[s] \in Nat /\ currentTerm[t] \in Nat
              BY <2>ok, <6>2 DEF TypeOK
            <6>4. currentTerm[n] > currentTerm[t] BY <4>2, <5>1, <6>3, Z3
            <6>. QED BY <6>4
          <5>. CASE IsNewerConfig(n, t)
            <6>1. n \in config[t] BY <4>1, <5>1 DEF Quorums
            <6>2. CanVoteForConfig(n, t, currentTerm[t] + 1)
              BY <4>1, <5>1 DEF BecomeLeader, Quorums
            <6>3. IsNewerOrEqualConfig(t, n) BY <6>2 DEF CanVoteForConfig
            <6>4. n \in Server BY <2>ok, <6>1 DEF Quorums, TypeOK
            <6>5. /\ IsNewerConfig(n, t) <=> ~IsNewerOrEqualConfig(t, n)
                  /\ NewerConfig(CV(n), CV(t)) <=> ~NewerOrEqualConfig(CV(t), CV(n))
              BY <2>ok, <6>4, NewerIsNotSymmetric
            <6>6. ~IsNewerOrEqualConfig(t, n) BY <5>1, <6>5
            <6>. QED BY <6>3, <6>6
          <5>. QED BY <5>1
        <4>. QED BY <2>ok, <4>1, <4>6 DEF BecomeLeader, CanVoteForConfig, Quorums, TypeOK
      <3>. QED BY <3>6
    <2>4. CASE UpdateTermsAction
      <3>1. PICK u, v \in Server : UpdateTerms(u, v) BY <2>4 DEF UpdateTermsAction
      <3>2. state' = [state EXCEPT ![v] = Secondary] BY <3>1 DEF UpdateTerms, UpdateTermsExpr
      <3>3. v \in DOMAIN state BY <2>ok DEF TypeOK
      <3>4. state'[v] = Secondary BY <3>2, <3>3, ExceptAtSame
      <3>5. SUFFICES ASSUME TRUE
            PROVE \A s \in Server : state'[s] = Primary =>
                       \A t \in Server : (state'[t] = Primary /\ currentTerm'[s] = currentTerm'[t]) => s = t
            BY DEF Safety, OnePrimaryPerTerm
      <3>6. TAKE s \in Server
      <3>7. SUFFICES ASSUME state'[s] = Primary
            PROVE \A t \in Server : (state'[t] = Primary /\ currentTerm'[s] = currentTerm'[t]) => s = t
            BY <3>5
      <3>8. TAKE t \in Server
      <3>9. SUFFICES ASSUME state'[t] = Primary, currentTerm'[s] = currentTerm'[t]
            PROVE s = t
            BY <3>7
      <3>10. s # v
        <4>1. SUFFICES ASSUME s = v PROVE FALSE OBVIOUS
        <4>. QED BY <3>4, <3>7, <4>1, PrimaryAndSecondaryAreDifferent
      <3>11. t # v
        <4>1. SUFFICES ASSUME t = v PROVE FALSE OBVIOUS
        <4>. QED BY <3>4, <3>9, <4>1, PrimaryAndSecondaryAreDifferent
      <3>12. state'[s] = state[s] BY <3>1, <3>10, UpdateTermsStateUnchangedAt
      <3>13. currentTerm'[s] = currentTerm[s] BY <3>1, <3>10, UpdateTermsCurrentTermUnchangedAt
      <3>14. state[s] = Primary BY <3>7, <3>12
      <3>15. state'[t] = state[t] BY <3>1, <3>11, UpdateTermsStateUnchangedAt
      <3>16. currentTerm'[t] = currentTerm[t] BY <3>1, <3>11, UpdateTermsCurrentTermUnchangedAt
      <3>17. state[t] = Primary BY <3>9, <3>15
      <3>18. currentTerm[s] = currentTerm[t] BY <3>9, <3>13, <3>16
      <3>19. Safety BY DEF IndAuto
      <3>20. OnePrimaryPerTerm BY <3>19 DEF Safety
      <3>21. s = t BY <3>14, <3>17, <3>18, <3>20 DEF OnePrimaryPerTerm
      <3>. QED BY <3>21
    <2>5. ReconfigAction \/ SendConfigAction \/ BecomeLeaderAction \/ UpdateTermsAction BY DEF Next
    <2>. QED BY <2>5, <2>1, <2>2, <2>3, <2>4
  <1>2. \A s \in Server : configVersion'[s] >= 1
    <2>1. CASE ReconfigAction
      <3>1. PICK p \in Server, newConfig \in SUBSET Server : Reconfig(p, newConfig) BY <2>1 DEF ReconfigAction
      <3>2. TAKE s \in Server
      <3>3. CASE s = p
        <4>1. configVersion' = [configVersion EXCEPT ![p] = configVersion[p] + 1] BY <3>1 DEF Reconfig
        <4>2. TypeOK BY DEF IndAuto
        <4>3. configVersion \in [Server -> Nat] BY <4>2 DEF TypeOK
        <4>4. p \in DOMAIN configVersion BY <4>3
        <4>5. [configVersion EXCEPT ![p] = configVersion[p] + 1][p] = configVersion[p] + 1
          BY <4>4, ExceptAtSame
        <4>6. configVersion'[p] = configVersion[p] + 1 BY <4>1, <4>5
        <4>7. configVersion[p] \in Nat BY <4>3, <3>1 DEF Reconfig
        <4>8. configVersion'[s] = configVersion[p] + 1 BY <3>3, <4>6
        <4>. QED BY <4>7, <4>8, Z3
      <3>4. CASE s # p
        <4>1. configVersion'[s] = configVersion[s] BY <3>1, <3>2, <3>4, ReconfigConfigVersionUnchangedAt
        <4>2. configVersion[s] >= 1 BY DEF IndAuto, StrConj_0
        <4>. QED BY <4>1, <4>2
      <3>. QED BY <3>3, <3>4
    <2>2. CASE SendConfigAction BY <2>2 DEF StrConj_0, SendConfig, IsNewerConfig, TypeOK
    <2>3. CASE BecomeLeaderAction BY <2>3 DEF StrConj_0, BecomeLeader
    <2>4. CASE UpdateTermsAction BY <2>4 DEF StrConj_0, UpdateTerms, UpdateTermsExpr
    <2>5. ReconfigAction \/ SendConfigAction \/ BecomeLeaderAction \/ UpdateTermsAction BY DEF Next
    <2>. QED BY <2>5, <2>1, <2>2, <2>3, <2>4
  <1>7. \A s \in Server : \E t \in config'[s] : currentTerm'[t] >= configTerm'[s]
    <2>1. TAKE s \in Server
    <2>2. CASE ReconfigAction
      <3>1. PICK p \in Server, newConfig \in SUBSET Server : Reconfig(p, newConfig) BY <2>2
      <3>2. TypeOK BY DEF IndAuto
      <3>3. CASE s # p
        <4>1. PICK t \in config[s] : currentTerm[t] >= configTerm[s] BY StrConj5Witness
        <4>2. config \in [Server -> SUBSET Server] BY <3>2 DEF TypeOK
        <4>3. t \in Server BY <2>1, <4>1, <4>2
        <4>4. currentTerm'[t] = currentTerm[t] BY <3>1, <4>3, ReconfigCurrentTermUnchangedAt
        <4>5. configTerm'[s] = configTerm[s] BY <3>1, <2>1, <3>3, ReconfigConfigTermUnchangedAt
        <4>6. config' = [config EXCEPT ![p] = newConfig] BY <3>1 DEF Reconfig
        <4>7. p \in DOMAIN config /\ s \in DOMAIN config BY <4>2
        <4>8. [config EXCEPT ![p] = newConfig][s] = config[s] BY <4>7, <3>3, ExceptAtOther
        <4>9. config'[s] = config[s] BY <4>6, <4>8
        <4>10. t \in config'[s] BY <4>1, <4>9
        <4>11. currentTerm'[t] >= configTerm'[s] BY <4>1, <4>4, <4>5
        <4>12. WITNESS t \in config'[s]
        <4>. QED BY <4>11
      <3>4. CASE s = p
        <4>1. config'[p] = newConfig BY <3>1, ReconfigConfigAtPrimary
        <4>2. p \in newConfig BY <3>1 DEF Reconfig
        <4>3. p \in config'[p] BY <4>1, <4>2
        <4>4. p \in config'[s] BY <3>4, <4>3
        <4>5. currentTerm'[p] = currentTerm[p] BY <3>1, ReconfigCurrentTermUnchangedAt
        <4>6. configTerm'[p] = currentTerm[p] BY <3>1, ReconfigConfigTermAtPrimary
        <4>7. currentTerm'[p] = configTerm'[p] BY <4>5, <4>6
        <4>8. configTerm'[p] = configTerm'[s] BY <3>4
        <4>9. currentTerm'[p] = configTerm'[s] BY <4>7, <4>8
        <4>10. TypeOK BY DEF IndAuto
        <4>11. currentTerm[p] \in Nat BY <4>10 DEF TypeOK
        <4>12. currentTerm'[p] \in Nat BY <4>5, <4>11
        <4>13. configTerm'[s] \in Nat BY <4>9, <4>12, Z3
        <4>14. currentTerm'[p] >= configTerm'[s] BY <4>9, <4>12, <4>13, Z3
        <4>15. WITNESS p \in config'[s]
        <4>. QED BY <4>14
      <3>. QED BY <3>3, <3>4
    <2>3. CASE SendConfigAction
      <3>1. PICK u, v \in Server : SendConfig(u, v) BY <2>3 DEF SendConfigAction
      <3>2. CASE s = v
        <4>1. PICK t \in config[u] : currentTerm[t] >= configTerm[u] BY StrConj5Witness
        <4>2. TypeOK BY DEF IndAuto
        <4>3. config \in [Server -> SUBSET Server] BY <4>2 DEF TypeOK
        <4>4. t \in Server BY <4>1, <4>3
        <4>5. config' = [config EXCEPT ![v] = config[u]] BY <3>1 DEF SendConfig
        <4>6. v \in DOMAIN config BY <4>3
        <4>7. [config EXCEPT ![v] = config[u]][v] = config[u] BY <4>6, ExceptAtSame
        <4>8. config'[v] = config[u] BY <4>5, <4>7
        <4>9. t \in config'[v] BY <4>1, <4>8
        <4>10. t \in config'[s] BY <3>2, <4>9
        <4>11. currentTerm'[t] = currentTerm[t] BY <3>1, <4>4, SendConfigCurrentTermUnchangedAt
        <4>12. configTerm'[v] = configTerm[u]
          BY <4>2, <3>1, SendConfigConfigTermAtRecipient
        <4>13. configTerm'[s] = configTerm[u] BY <3>2, <4>12
        <4>14. currentTerm'[t] >= configTerm'[s] BY <4>1, <4>11, <4>13
        <4>15. WITNESS t \in config'[s]
        <4>. QED BY <4>14
      <3>3. CASE s # v
        <4>1. PICK t \in config[s] : currentTerm[t] >= configTerm[s] BY StrConj5Witness
        <4>2. TypeOK BY DEF IndAuto
        <4>3. config \in [Server -> SUBSET Server] BY <4>2 DEF TypeOK
        <4>4. t \in Server BY <2>1, <4>1, <4>3
        <4>5. config'[s] = config[s] BY <4>2, <3>1, <3>3, SendConfigConfigOutsideRecipient
        <4>6. t \in config'[s] BY <4>1, <4>5
        <4>7. currentTerm'[t] = currentTerm[t] BY <3>1, <4>4, SendConfigCurrentTermUnchangedAt
        <4>8. configTerm'[s] = configTerm[s]
          BY <4>2, <3>1, <2>1, <3>3, SendConfigConfigTermOutsideRecipient
        <4>9. currentTerm'[t] >= configTerm'[s] BY <4>1, <4>7, <4>8
        <4>10. WITNESS t \in config'[s]
        <4>. QED BY <4>9
      <3>. QED BY <3>2, <3>3
    <2>4. CASE BecomeLeaderAction
      <3>1. PICK p \in Server : \E Q \in Quorums(config[p]) : BecomeLeader(p, Q) BY <2>4 DEF BecomeLeaderAction
      <3>2. PICK Q \in Quorums(config[p]) : BecomeLeader(p, Q) BY <3>1
      <3>3. PICK t \in config[s] : currentTerm[t] >= configTerm[s] BY StrConj5Witness
      <3>4. config'[s] = config[s] BY <3>2, BecomeLeaderConfigUnchangedAt
      <3>5. t \in config'[s] BY <3>3, <3>4
      <3>6. currentTerm'[t] >= currentTerm[t]
        <4>1. CASE t \in Q
          <5>1. TypeOK BY DEF IndAuto
          <5>2. config \in [Server -> SUBSET Server] BY <5>1 DEF TypeOK
          <5>3. t \in Server BY <2>1, <3>3, <5>2
          <5>. QED BY <3>2, <4>1, <5>3, BecomeLeaderCurrentTermRaisedAt
        <4>2. CASE t \notin Q
          <5>1. TypeOK BY DEF IndAuto
          <5>2. config \in [Server -> SUBSET Server] BY <5>1 DEF TypeOK
          <5>3. t \in Server BY <2>1, <3>3, <5>2
          <5>4. currentTerm \in [Server -> Nat] BY <5>1 DEF TypeOK
          <5>5. currentTerm[t] \in Nat BY <5>3, <5>4
          <5>6. currentTerm'[t] = currentTerm[t]
            BY <3>2, <4>2, <5>3, BecomeLeaderCurrentTermUnchangedAt
          <5>. QED BY <5>5, <5>6, Z3
        <4>. QED BY <4>1, <4>2
      <3>7. CASE s = p
        <4>1. p \in config[p] BY <3>2 DEF BecomeLeader
        <4>2. config'[p] = config[p] BY <3>2, BecomeLeaderConfigUnchangedAt
        <4>3. p \in config'[p] BY <4>1, <4>2
        <4>4. configTerm'[p] = currentTerm[p] + 1
          BY <3>2, BecomeLeaderConfigTermAtPrimary
        <4>5. currentTerm'[p] = currentTerm[p] + 1
          BY <3>2, BecomeLeaderCurrentTermAtLeader
        <4>6. currentTerm'[p] = configTerm'[p] BY <4>4, <4>5
        <4>7. TypeOK BY DEF IndAuto
        <4>8. currentTerm \in [Server -> Nat] BY <4>7 DEF TypeOK
        <4>9. currentTerm[p] \in Nat BY <3>1, <4>8
        <4>10. currentTerm'[p] \in Nat BY <4>5, <4>9
        <4>11. currentTerm'[p] >= configTerm'[p] BY <4>6, <4>10, Z3
        <4>12. p \in config'[s] BY <3>7, <4>3
        <4>13. currentTerm'[p] >= configTerm'[s] BY <3>7, <4>11
        <4>14. WITNESS p \in config'[s]
        <4>. QED BY <4>13
      <3>8. CASE s # p
        <4>1. configTerm'[s] = configTerm[s]
          BY <3>2, <3>8, BecomeLeaderConfigTermUnchangedAt
        <4>2. currentTerm[t] >= configTerm'[s] BY <3>3, <4>1
        <4>3. currentTerm'[t] >= configTerm'[s]
          <5>1. CASE t \in Q
            <6>1. TypeOK BY DEF IndAuto
            <6>2. config \in [Server -> SUBSET Server] BY <6>1 DEF TypeOK
            <6>3. t \in Server BY <2>1, <3>3, <6>2
            <6>4. currentTerm \in [Server -> Nat] BY <6>1 DEF TypeOK
            <6>5. currentTerm[p] \in Nat BY <3>1, <6>4
            <6>6. currentTerm[t] \in Nat BY <6>3, <6>4
            <6>7. configTerm \in [Server -> Nat] BY <6>1 DEF TypeOK
            <6>8. configTerm[s] \in Nat BY <2>1, <6>7
            <6>9. configTerm'[s] \in Nat BY <4>1, <6>8
            <6>10. currentTerm' = [x \in Server |->
                                      IF x \in Q THEN currentTerm[p] + 1
                                      ELSE currentTerm[x]]
              BY <3>2 DEF BecomeLeader
            <6>11. [x \in Server |->
                       IF x \in Q THEN currentTerm[p] + 1
                       ELSE currentTerm[x]][t]
                    = currentTerm[p] + 1
              BY <5>1, <6>3
            <6>12. currentTerm'[t] = currentTerm[p] + 1 BY <6>10, <6>11
            <6>13. CanVoteForConfig(t, p, currentTerm[p] + 1)
              BY <3>2, <5>1 DEF BecomeLeader, Quorums
            <6>14. currentTerm[t] < currentTerm[p] + 1 BY <6>13 DEF CanVoteForConfig
            <6>. QED BY <4>2, <6>5, <6>6, <6>9, <6>12, <6>14, Z3
          <5>2. CASE t \notin Q
            <6>1. TypeOK BY DEF IndAuto
            <6>2. config \in [Server -> SUBSET Server] BY <6>1 DEF TypeOK
            <6>3. t \in Server BY <2>1, <3>3, <6>2
            <6>4. currentTerm'[t] = currentTerm[t]
              BY <3>2, <5>2, <6>3, BecomeLeaderCurrentTermUnchangedAt
            <6>. QED BY <4>2, <6>4
          <5>. QED BY <5>1, <5>2
        <4>4. WITNESS t \in config'[s]
        <4>. QED BY <3>5, <4>3
      <3>. QED BY <3>7, <3>8
    <2>5. CASE UpdateTermsAction
      <3>1. PICK u, v \in Server : UpdateTerms(u, v) BY <2>5
      <3>2. PICK t \in config[s] : currentTerm[t] >= configTerm[s] BY StrConj5Witness
      <3>3. config'[s] = config[s] BY <3>1 DEF UpdateTerms
      <3>4. t \in config'[s] BY <3>2, <3>3
      <3>5. TypeOK BY DEF IndAuto
      <3>6. config \in [Server -> SUBSET Server] BY <3>5 DEF TypeOK
      <3>7. t \in Server BY <2>1, <3>2, <3>6
      <3>8. configTerm'[s] = configTerm[s] BY <3>1, UpdateTermsConfigTermUnchangedAt
      <3>9. currentTerm \in [Server -> Nat] BY <3>5 DEF TypeOK
      <3>10. currentTerm[t] \in Nat BY <3>7, <3>9
      <3>11. configTerm \in [Server -> Nat] BY <3>5 DEF TypeOK
      <3>12. configTerm[s] \in Nat BY <2>1, <3>11
      <3>13. configTerm'[s] \in Nat BY <3>8, <3>12
      <3>14. currentTerm'[t] >= configTerm'[s]
        <4>1. CASE t = v
          <5>1. currentTerm' = [currentTerm EXCEPT ![v] = currentTerm[u]]
            BY <3>1 DEF UpdateTerms, UpdateTermsExpr
          <5>2. currentTerm \in [Server -> Nat] BY <3>5 DEF TypeOK
          <5>3. v \in DOMAIN currentTerm BY <5>2
          <5>4. t \in DOMAIN currentTerm BY <4>1, <5>3
          <5>5. [currentTerm EXCEPT ![v] = currentTerm[u]][t] = currentTerm[u]
            BY <4>1, <5>4, ExceptAtSame
          <5>6. currentTerm'[t] = currentTerm[u] BY <5>1, <5>5
          <5>7. currentTerm[u] > currentTerm[v] BY <3>1 DEF UpdateTerms, UpdateTermsExpr
          <5>8. currentTerm[v] = currentTerm[t] BY <4>1
          <5>9. currentTerm'[t] > currentTerm[t] BY <5>6, <5>7, <5>8, Z3
          <5>10. currentTerm[t] >= configTerm'[s] BY <3>2, <3>8, Z3
          <5>11. currentTerm'[t] >= currentTerm[t] BY <5>9, <3>10, Z3
          <5>12. currentTerm[u] \in Nat BY <3>1, <3>9
          <5>13. currentTerm'[t] \in Nat BY <5>6, <5>12, Z3
          <5>14. currentTerm'[t] >= configTerm'[s]
            BY <5>10, <5>11, <5>13, <3>10, <3>13, NatGeTrans
          <5>. QED BY <5>14
        <4>2. CASE t # v
          <5>1. currentTerm'[t] = currentTerm[t]
            BY IndAuto, <3>1, <3>7, <4>2, UpdateTermsCurrentTermUnchangedAt
          <5>. QED BY <3>2, <3>8, <5>1
        <4>. QED BY <4>1, <4>2
      <3>15. WITNESS t \in config'[s]
      <3>. QED BY <3>14
    <2>6. ReconfigAction \/ SendConfigAction \/ BecomeLeaderAction \/ UpdateTermsAction BY DEF Next
    <2>. QED BY <2>6, <2>2, <2>3, <2>4, <2>5
  <1>8. StrConj_5' BY <1>7 DEF StrConj_5
  <1>9. \A s \in Server : state'[s] = Primary => configTerm'[s] = currentTerm'[s]
    <2>1. CASE ReconfigAction
      <3>1. PICK p \in Server, newConfig \in SUBSET Server : Reconfig(p, newConfig) BY <2>1
      <3>2. TAKE s \in Server
      <3>3. SUFFICES ASSUME state'[s] = Primary PROVE configTerm'[s] = currentTerm'[s] OBVIOUS
      <3>4. CASE s = p
        <4>1. configTerm'[p] = currentTerm[p] BY <3>1, ReconfigConfigTermAtPrimary
        <4>2. currentTerm'[p] = currentTerm[p] BY <3>1, ReconfigCurrentTermUnchangedAt
        <4>3. configTerm'[s] = currentTerm'[s] BY <3>4, <4>1, <4>2, Z3
        <4>. QED BY <4>3
      <3>5. CASE s # p
        <4>1. state'[s] = state[s] BY <3>1, ReconfigStateUnchangedAt
        <4>2. state[s] = Primary BY <3>3, <4>1, Z3
        <4>3. configTerm[s] = currentTerm[s] BY <4>2 DEF IndAuto, StrConj_6
        <4>4. configTerm'[s] = configTerm[s] BY <3>1, <3>5, ReconfigConfigTermUnchangedAt
        <4>5. currentTerm'[s] = currentTerm[s] BY <3>1, ReconfigCurrentTermUnchangedAt
        <4>6. configTerm'[s] = currentTerm'[s] BY <4>3, <4>4, <4>5
        <4>. QED BY <4>6
      <3>. QED BY <3>2, <3>3, <3>4, <3>5
    <2>2. CASE SendConfigAction
      <3>1. PICK u, v \in Server : SendConfig(u, v) BY <2>2 DEF SendConfigAction
      <3>2. TAKE s \in Server
      <3>3. SUFFICES ASSUME state'[s] = Primary PROVE configTerm'[s] = currentTerm'[s] OBVIOUS
      <3>4. CASE s = v
        <4>1. state'[v] = Secondary BY <3>1 DEF SendConfig
        <4>. QED BY <3>3, <3>4, <4>1, PrimaryAndSecondaryAreDifferent
      <3>5. CASE s # v
        <4>1. state'[s] = state[s] BY <3>1, <3>3 DEF SendConfig
        <4>2. state[s] = Primary BY <3>3, <4>1, Z3
        <4>3. configTerm[s] = currentTerm[s] BY <4>2 DEF IndAuto, StrConj_6
        <4>4. TypeOK BY DEF IndAuto
        <4>5. \A t \in Server : t # v => configTerm'[t] = configTerm[t]
          BY <4>4, <3>1, SendConfigConfigTermOutsideRecipient
        <4>6. configTerm'[s] = configTerm[s] BY <3>2, <3>5, <4>5
        <4>7. currentTerm'[s] = currentTerm[s] BY <3>1, SendConfigCurrentTermUnchangedAt
        <4>. QED BY <4>3, <4>6, <4>7
      <3>. QED BY <3>2, <3>3, <3>4, <3>5
    <2>3. CASE BecomeLeaderAction
      <3>1. PICK p \in Server : \E Q \in Quorums(config[p]) : BecomeLeader(p, Q) BY <2>3 DEF BecomeLeaderAction
      <3>2. PICK Q \in Quorums(config[p]) : BecomeLeader(p, Q) BY <3>1
      <3>3. TAKE s \in Server
      <3>4. SUFFICES ASSUME state'[s] = Primary PROVE configTerm'[s] = currentTerm'[s] OBVIOUS
      <3>5. state'[p] = Primary BY <3>2 DEF BecomeLeader
      <3>6. CASE s = p
        <4>1. configTerm'[p] = currentTerm[p] + 1
          BY <3>2, BecomeLeaderConfigTermAtPrimary
        <4>2. currentTerm'[p] = currentTerm[p] + 1
          BY <3>2, BecomeLeaderCurrentTermAtLeader
        <4>. QED BY <3>6, <4>1, <4>2
      <3>7. CASE s # p
        <4>1. s \notin Q
          <5>1. SUFFICES ASSUME s \in Q PROVE FALSE OBVIOUS
          <5>2. state'[s] = Secondary BY <3>2, <3>7, <5>1 DEF BecomeLeader
          <5>. QED BY <3>4, <5>2, PrimaryAndSecondaryAreDifferent
        <4>2. state'[s] = state[s] BY <3>2, <4>1 DEF BecomeLeader, TypeOK
        <4>3. state[s] = Primary BY <3>4, <4>2
        <4>4. configTerm[s] = currentTerm[s] BY <4>3 DEF IndAuto, StrConj_6
        <4>5. configTerm'[s] = configTerm[s]
          BY <3>2, <3>7, BecomeLeaderConfigTermUnchangedAt
        <4>6. currentTerm'[s] = currentTerm[s]
          BY <3>2, <4>1, BecomeLeaderCurrentTermUnchangedAt
        <4>. QED BY <4>4, <4>5, <4>6
      <3>. QED BY <3>2, <3>3, <3>4, <3>5, <3>6, <3>7
    <2>4. CASE UpdateTermsAction
      <3>1. PICK u, v \in Server : UpdateTerms(u, v) BY <2>4
      <3>2. TAKE s \in Server
      <3>3. SUFFICES ASSUME state'[s] = Primary PROVE configTerm'[s] = currentTerm'[s] OBVIOUS
      <3>4. CASE s = v
        <4>1. state'[s] = Secondary BY <3>1, <3>4, UpdateTermsFacts
        <4>. QED BY <3>3, <4>1, PrimaryAndSecondaryAreDifferent
      <3>5. CASE s # v
        <4>1. state'[s] = state[s] BY <3>1, <3>5, UpdateTermsStateUnchangedAt
        <4>2. state[s] = Primary BY <3>3, <4>1, Z3
        <4>3. configTerm[s] = currentTerm[s] BY <4>2 DEF IndAuto, StrConj_6
        <4>4. configTerm'[s] = configTerm[s] BY <3>1 DEF UpdateTerms
        <4>5. currentTerm'[s] = currentTerm[s] BY <3>1, <3>5, UpdateTermsCurrentTermUnchangedAt
        <4>. QED BY <4>3, <4>4, <4>5
      <3>. QED BY <3>2, <3>3, <3>4, <3>5
    <2>5. ReconfigAction \/ SendConfigAction \/ BecomeLeaderAction \/ UpdateTermsAction BY DEF Next
    <2>. QED BY <2>5, <2>1, <2>2, <2>3, <2>4
  <1>10. StrConj_6' BY <1>9 DEF StrConj_6
  <1>11. StrConj_8'
    <2>ok. TypeOK BY DEF IndAuto
    <2>1. CASE ReconfigAction
      <3>1. PICK p \in Server, newConfig \in SUBSET Server : Reconfig(p, newConfig) BY <2>1
      <3>2. p \in ActiveConfigSet BY <3>1, ReconfigImpliesInActiveConfigSet DEF IndAuto
      <3>3. \A s \in ActiveConfigSet' : config[s] = config[p] BY <3>1, ReconfigImpliesActiveConfigSetHaveSameConfig DEF IndAuto, ActiveConfigSet
      <3>4. \A t \in ActiveConfigSet' : config'[t] = newConfig \/ config'[t] = config[p]
        <4>1. TAKE t \in ActiveConfigSet'
        <4>2. t \in Server BY <4>1 DEF ActiveConfigSet, ConfigDisabled, Quorums
        <4>3. CASE t = p
          <5>1. config'[p] = newConfig BY <3>1, ReconfigConfigAtPrimary
          <5>. QED BY <4>3, <5>1
        <4>4. CASE t # p
          <5>1. config[t] = config[p] BY <3>3, <4>1
          <5>2. config' = [config EXCEPT ![p] = newConfig] BY <3>1 DEF Reconfig
          <5>3. config \in [Server -> SUBSET Server] BY <2>ok DEF TypeOK
          <5>4. p \in DOMAIN config BY <5>3
          <5>5. t \in DOMAIN config BY <4>2, <5>3
          <5>6. [config EXCEPT ![p] = newConfig][t] = config[t]
            BY <5>4, <5>5, <4>4, ExceptAtOther
          <5>7. config'[t] = config[t] BY <5>2, <5>6
          <5>. QED BY <5>1, <5>7
        <4>. QED BY <4>3, <4>4
      <3>5. QuorumsOverlap(config[p], newConfig) BY <2>ok, <3>1 DEF Reconfig, TypeOK
      <3>. QED BY <2>ok, <3>1, <3>4, <3>5, QuorumsOverlapIsCommutative, StaticQuorumsOverlap DEF StrConj_8, QuorumsOverlap, Quorums, TypeOK, ActiveConfigSet
    <2>2. CASE SendConfigAction
      <3>1. PICK u \in Server, v \in Server : SendConfig(u, v) BY <2>2
      <3>2. \A n \in Server : n # v => config[n] = config'[n]
        <4>1. TAKE n \in Server
        <4>. SUFFICES ASSUME n # v PROVE config[n] = config'[n] BY <4>1
        <4>2. config'[n] = config[n] BY <2>ok, <3>1, SendConfigConfigOutsideRecipient
        <4>. QED BY <4>2
      <3>3. \A n \in ActiveConfigSet' : n # v => n \in ActiveConfigSet BY <3>1, SendConfigActiveConfigSetIdenticalExceptRecipient DEF IndAuto
      <3>4. \A s, t \in ActiveConfigSet' : (s # v /\ t # v) => QuorumsOverlap(config[s], config[t])'
        <4>1. \A s, t \in ActiveConfigSet' : (s # v /\ t # v) => QuorumsOverlap(config[s], config[t]) BY <3>3 DEF IndAuto, StrConj_8, ActiveConfigSet
        <4>. QED BY <3>2, <4>1 DEF ActiveConfigSet, ConfigDisabled
      <3>5. \A s, t \in ActiveConfigSet' : (s = v /\ t # v) => QuorumsOverlap(config[s], config[t])'
        <4>1. TAKE s, t \in ActiveConfigSet'
        <4>2. SUFFICES ASSUME s = v, t # v PROVE QuorumsOverlap(config[s], config[t])' OBVIOUS
        <4>. CASE u \in ActiveConfigSet'
          <5>1. t \in ActiveConfigSet /\ u \in ActiveConfigSet BY <3>1, <3>3, <4>1, <4>2 DEF SendConfig, IsNewerConfig, TypeOK
          <5>2. QuorumsOverlap(config[u], config[t]) BY <5>1, QuorumsOverlapIsCommutative DEF IndAuto, StrConj_8, ActiveConfigSet
          <5>3. t \in Server BY <5>1 DEF ActiveConfigSet
          <5>4. config'[t] = config[t] BY <2>ok, <3>1, <4>2, <5>3, SendConfigConfigOutsideRecipient
          <5>5. config'[s] = config[u] BY <2>ok, <3>1, <4>2, TypeOKAndNext DEF SendConfig, TypeOK
          <5>. QED BY <5>2, <5>4, <5>5
        <4>. CASE u \notin ActiveConfigSet'
          <5>20. ~ConfigDisabled(s)' BY <4>1 DEF ActiveConfigSet
          <5>21. ConfigDisabled(u)' BY <4>1 DEF ActiveConfigSet
          <5>22. u # v BY <3>1 DEF SendConfig, IsNewerConfig, NewerConfig
          <5>23. config'[u] = config[u] BY <2>ok, <3>1, <5>22, SendConfigConfigOutsideRecipient
          <5>24. config'[v] = config[u] BY <2>ok, <3>1, SendConfigConfigAtRecipient
          <5>25. configTerm'[u] = configTerm[u]
            BY <2>ok, <3>1, <5>22, SendConfigConfigTermOutsideRecipient
          <5>26. configVersion'[u] = configVersion[u]
            BY <2>ok, <3>1, <5>22, SendConfigConfigVersionOutsideRecipient
          <5>27. configTerm'[v] = configTerm[u] BY <2>ok, <3>1, SendConfigConfigTermAtRecipient
          <5>28. configVersion'[v] = configVersion[u]
            BY <2>ok, <3>1, SendConfigConfigVersionAtRecipient
          <5>29. CV(u)' = CV(v)' BY <5>25, <5>26, <5>27, <5>28 DEF CV
          <5>30. ConfigDisabled(v)'
            <6>20. \A Q \in Quorums(config[v])' : \E n \in Q : NewerConfig(CV(n)', CV(v)')
              <7>20. TAKE Q \in Quorums(config[v])'
              <7>21. Q \in Quorums(config'[u]) BY <7>20, <5>23, <5>24
              <7>22. PICK n \in Q : NewerConfig(CV(n)', CV(u)') BY <5>21, <7>21 DEF ConfigDisabled
              <7>. QED BY <7>22, <5>29
            <6>. QED BY <6>20 DEF ConfigDisabled
          <5>31. ConfigDisabled(s)' BY <4>2, <5>30
          <5>32. FALSE BY <5>20, <5>31
          <5>. QED BY <5>32
        <4>. QED OBVIOUS
      <3>6. \A s, t \in ActiveConfigSet' : (s # v /\ t = v) => QuorumsOverlap(config[s], config[t])'
        <4>1. TAKE s, t \in ActiveConfigSet'
        <4>2. SUFFICES ASSUME s # v, t = v PROVE QuorumsOverlap(config[s], config[t])' OBVIOUS
        <4>3. s \in ActiveConfigSet BY <4>1, <4>2, <3>3
        <4>4. u \in ActiveConfigSet
          <5>1. SUFFICES ASSUME u \notin ActiveConfigSet PROVE FALSE OBVIOUS
          <5>2. ConfigDisabled(u) BY <5>1 DEF ActiveConfigSet
          <5>3. ConfigDisabled(v)' BY <2>ok, <3>1, <5>2, SendConfigCopiesDisabledConfig
          <5>4. ~ConfigDisabled(t)' BY <4>1 DEF ActiveConfigSet
          <5>. QED BY <4>2, <5>3, <5>4 DEF ActiveConfigSet
        <4>5. QuorumsOverlap(config[s], config[u]) BY <4>3, <4>4 DEF IndAuto, StrConj_8, ActiveConfigSet
        <4>6. \A n \in Server : n # v => config'[n] = config[n]
          BY <2>ok, <3>1, SendConfigConfigOutsideRecipient
        <4>7. s \in Server BY <4>1 DEF ActiveConfigSet
        <4>8. config'[s] = config[s] BY <4>2, <4>6, <4>7
        <4>9. config'[v] = config[u] BY <2>ok, <3>1, SendConfigConfigAtRecipient
        <4>10. config'[t] = config[u] BY <4>2, <4>9
        <4>. QED BY <4>5, <4>8, <4>10 DEF QuorumsOverlap
      <3>7. \A s, t \in ActiveConfigSet' : (s = v /\ t = v) => QuorumsOverlap(config[s], config[t])'
        <4>1. TAKE s, t \in ActiveConfigSet'
        <4>2. SUFFICES ASSUME s = v, t = v PROVE QuorumsOverlap(config[s], config[t])' OBVIOUS
        <4>3. config'[s] = config[u] BY <2>ok, <3>1, <4>2, TypeOKAndNext DEF SendConfig, TypeOK
        <4>4. config'[t] = config[u] BY <2>ok, <3>1, <4>2, TypeOKAndNext DEF SendConfig, TypeOK
        <4>5. QuorumsOverlap(config[u], config[u]) BY <2>ok, ConfigQuorumsOverlap DEF TypeOK
        <4>. QED BY <4>3, <4>4, <4>5 DEF QuorumsOverlap
      <3>. QED BY <3>4, <3>5, <3>6, <3>7 DEF StrConj_8, ActiveConfigSet
    <2>3. CASE BecomeLeaderAction
      <3>1. \A s \in Server : Quorums(config'[s]) = Quorums(config[s]) BY <2>3 DEF BecomeLeader, Quorums
      <3>2. \A s, t \in Server : QuorumsOverlap(config[s], config[t]) <=> QuorumsOverlap(config[s], config[t])' BY <3>1 DEF QuorumsOverlap
      <3>3. \A s \in ActiveConfigSet' : s \in ActiveConfigSet BY <2>3, BecomeLeaderActiveConfigSetIdentical DEF ActiveConfigSet
      <3>. QED BY <3>2, <3>3 DEF IndAuto, StrConj_8, ActiveConfigSet, ConfigDisabled, Quorums, TypeOK
    <2>4. CASE UpdateTermsAction
      <3>1. PICK u \in Server, v \in Server : UpdateTerms(u, v) BY <2>4 DEF UpdateTermsAction
      <3>2. \A s \in ActiveConfigSet' : s \in ActiveConfigSet
        <4>1. TAKE s \in ActiveConfigSet'
        <4>2. s \in Server BY <4>1 DEF ActiveConfigSet
        <4>3. ~ConfigDisabled(s)' BY <4>1 DEF ActiveConfigSet
        <4>4. ~ConfigDisabled(s) BY <3>1, <4>2, <4>3, UpdateTermsPreservesConfigDisabled
        <4>. QED BY <4>2, <4>4 DEF ActiveConfigSet
      <3>3. \A s, t \in Server : QuorumsOverlap(config[s], config[t]) <=> QuorumsOverlap(config[s], config[t])'
        BY <3>1 DEF UpdateTerms, QuorumsOverlap, Quorums
      <3>. QED BY <3>2, <3>3 DEF IndAuto, StrConj_8, ActiveConfigSet, ConfigDisabled, Quorums, TypeOK
    <2>5. ReconfigAction \/ SendConfigAction \/ BecomeLeaderAction \/ UpdateTermsAction BY DEF Next
    <2>. QED BY <2>5, <2>1, <2>2, <2>3, <2>4
  <1>12. \A s, t \in Server : \A Q \in QuorumsAt(s)' : \E n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s)
    <2>ok. TypeOK BY DEF IndAuto
    <2>1. CASE ReconfigAction
      <3>1. PICK p \in Server, newConfig \in SUBSET Server : Reconfig(p, newConfig) BY <2>1
      <3>2. TAKE s \in Server
      <3>3. TAKE t \in Server
      <3>4. TAKE Q \in QuorumsAt(s)'
      <3>5. CASE s # p
        <4>1. config' = [config EXCEPT ![p] = newConfig] BY <3>1 DEF Reconfig
        <4>2. config \in [Server -> SUBSET Server] BY <2>ok DEF TypeOK
        <4>3. p \in DOMAIN config /\ s \in DOMAIN config BY <4>2
        <4>4. [config EXCEPT ![p] = newConfig][s] = config[s] BY <3>5, <4>3, ExceptAtOther
        <4>5. config'[s] = config[s] BY <4>1, <4>4
        <4>6. Q \in Quorums(config'[s]) BY <3>4 DEF QuorumsAt
        <4>7. Q \in Quorums(config[s]) BY <4>5, <4>6
        <4>8. PICK n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <4>7 DEF IndAuto, StrConj_10, QuorumsAt
        <4>9. CASE currentTerm[n] >= currentTerm[t]
          <5>1. TypeOK BY DEF IndAuto
          <5>2. n \in Server BY <4>7, <4>8, <5>1 DEF Quorums, TypeOK
          <5>3. currentTerm'[n] = currentTerm[n] BY <3>1, <5>2, ReconfigCurrentTermUnchangedAt
          <5>4. currentTerm'[t] = currentTerm[t] BY <3>1, ReconfigCurrentTermUnchangedAt
          <5>5. currentTerm'[n] >= currentTerm'[t] BY <4>9, <5>3, <5>4
          <5>6. WITNESS n \in Q
          <5>. QED BY <4>8, <5>5
        <4>10. CASE IsNewerConfig(n, s)
          <5>1. TypeOK BY DEF IndAuto
          <5>2. n \in Server BY <4>7, <4>8, <5>1 DEF Quorums, TypeOK
          <5>3. NewerOrEqualConfig(CV(n)', CV(n))
            BY <5>1, <3>1, <5>2, ReconfigImpliesNewerOrEqualConfig
          <5>4. NewerConfig(CV(n), CV(s)) BY <4>10, <5>2, <3>2, NewerConfigEquivalence
          <5>5. CV(s)' = CV(s) BY <5>1, <3>1, <3>5, ReconfigCVUnchangedAt
          <5>6. NewerConfig(CV(n)', CV(s))
            BY <1>0, <2>ok, <5>2, <3>2, <5>4, <5>3, NewerConfigMonotoneLeft
          <5>7. NewerConfig(CV(n)', CV(s)') BY <5>5, <5>6
          <5>8. (\/ configTerm[n] > configTerm[s]
                  \/ /\ configTerm[n] = configTerm[s]
                     /\ configVersion[n] > configVersion[s])'
            BY <5>7 DEF NewerConfig, CV
          <5>9. IsNewerConfig(n, s)' BY <5>8 DEF IsNewerConfig
          <5>10. WITNESS n \in Q
          <5>. QED BY <4>8, <5>9
        <4>. QED BY <4>8, <4>9, <4>10
      <3>6. CASE s = p
        <4>1. PICK pQ \in Quorums(config[p]) : \A n \in pQ : currentTerm[n] = currentTerm[p] BY <3>1 DEF Reconfig, ConfigIsCommitted, QuorumsAt
        <4>2. config'[p] = newConfig BY <2>ok, <3>1, ReconfigConfigAtPrimary
        <4>3. Q \in Quorums(config'[p]) BY <3>4, <3>6 DEF QuorumsAt
        <4>4. Q \in Quorums(newConfig) BY <4>2, <4>3
        <4>5. QuorumsOverlap(config[p], newConfig) BY <3>1 DEF Reconfig
        <4>6. PICK n \in Q : n \in pQ BY <4>1, <4>4, <4>5 DEF QuorumsOverlap
        <4>7. TypeOK BY DEF IndAuto
        <4>8. n \in Server BY <4>1, <4>6, <4>7 DEF Quorums, TypeOK
        <4>9. currentTerm[n] = currentTerm[p] BY <4>1, <4>6
        <4>10. \A x \in Server : currentTerm[p] >= currentTerm[x]
          BY <3>1, ReconfigImpliesCurrentTermGreaterThanCurrentTerms DEF IndAuto
        <4>11. currentTerm[p] >= currentTerm[t] BY <3>3, <4>10
        <4>12. currentTerm[n] >= currentTerm[t] BY <4>9, <4>11
        <4>13. currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <4>12
        <4>14. WITNESS n \in Q
        <4>. QED BY <4>13
      <3>. QED BY <3>5, <3>6
    <2>2. CASE SendConfigAction
      <3>1. PICK u, v \in Server : SendConfig(u, v) BY <2>2 DEF SendConfigAction
      <3>2. TAKE s \in Server
      <3>3. TAKE t \in Server
      <3>4. TAKE Q \in QuorumsAt(s)'
      <3>5. CASE s # v
        <4>1. TypeOK BY DEF IndAuto
        <4>2. \A x \in Server : x # v => config'[x] = config[x]
          BY <4>1, <3>1, SendConfigConfigOutsideRecipient
        <4>3. config'[s] = config[s] BY <3>2, <3>5, <4>2
        <4>4. Q \in Quorums(config[s]) BY <3>4, <4>3 DEF QuorumsAt
        <4>5. PICK n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <4>4 DEF IndAuto, StrConj_10, QuorumsAt
        <4>5a. n \in Server BY <4>1, <4>4, <4>5 DEF Quorums, TypeOK
        <4>6. CASE currentTerm[n] >= currentTerm[t]
          <5>1. currentTerm'[n] = currentTerm[n] BY <3>1, <4>5a, SendConfigCurrentTermUnchangedAt
          <5>2. currentTerm'[t] = currentTerm[t] BY <3>1, SendConfigCurrentTermUnchangedAt
          <5>3. currentTerm'[n] >= currentTerm'[t] BY <4>6, <5>1, <5>2
          <5>4. WITNESS n \in Q
          <5>. QED BY <4>5, <5>3
        <4>7. CASE IsNewerConfig(n, s)
          <5>1. NewerOrEqualConfig(CV(n)', CV(n)) BY <2>ok, <3>1, <4>5a, SendConfigCVMonotoneAt
          <5>2. configTerm'[s] = configTerm[s]
            BY <2>ok, <3>1, <3>2, <3>5, SendConfigConfigTermOutsideRecipient
          <5>3. configVersion'[s] = configVersion[s]
            BY <2>ok, <3>1, <3>2, <3>5, SendConfigConfigVersionOutsideRecipient
          <5>4. CV(s)' = CV(s) BY <5>2, <5>3 DEF CV
          <5>5. NewerConfig(CV(n), CV(s)) BY <4>7, <4>5a, <3>2, NewerConfigEquivalence
          <5>6. NewerConfig(CV(n)', CV(s))
            BY <1>0, <2>ok, <4>5a, <3>2, <5>5, <5>1, NewerConfigMonotoneLeft
          <5>7. NewerConfig(CV(n)', CV(s)') BY <5>4, <5>6
          <5>8. (\/ configTerm[n] > configTerm[s]
                  \/ /\ configTerm[n] = configTerm[s]
                     /\ configVersion[n] > configVersion[s])'
            BY <5>7 DEF NewerConfig, CV
          <5>9. IsNewerConfig(n, s)' BY <5>8 DEF IsNewerConfig
          <5>10. WITNESS n \in Q
          <5>. QED BY <4>5, <5>9
        <4>. QED BY <4>5, <4>6, <4>7
      <3>6. CASE s = v
        <4>1. \A Q_0 \in Quorums(config[u]) : \E n \in Q_0 : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, u)
          BY <3>1 DEF IndAuto, StrConj_10, QuorumsAt
        <4>2. config'[s] = config[u] BY <2>ok, <3>1, <3>6, SendConfigConfigAtRecipient
        <4>3. Q \in Quorums(config[u]) BY <3>4, <4>2 DEF QuorumsAt
        <4>4. PICK n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, u) BY <4>1, <4>3
        <4>4a. n \in Server BY <4>3, <4>4 DEF Quorums, TypeOK
        <4>5. CASE currentTerm[n] >= currentTerm[t]
          <5>1. currentTerm'[n] = currentTerm[n] BY <3>1, <4>4a, SendConfigCurrentTermUnchangedAt
          <5>2. currentTerm'[t] = currentTerm[t] BY <3>1, SendConfigCurrentTermUnchangedAt
          <5>3. currentTerm'[n] >= currentTerm'[t] BY <4>5, <5>1, <5>2
          <5>4. WITNESS n \in Q
          <5>. QED BY <4>4, <4>5
        <4>6. CASE IsNewerConfig(n, u)
          <5>1. NewerOrEqualConfig(CV(n)', CV(n)) BY <2>ok, <3>1, <4>4a, SendConfigCVMonotoneAt
          <5>2. configTerm'[s] = configTerm[u] BY <3>1, <3>6, SendConfigConfigTermAtRecipient
          <5>3. configVersion'[s] = configVersion[u] BY <3>1, <3>6, SendConfigConfigVersionAtRecipient
          <5>4. CV(s)' = CV(u) BY <5>2, <5>3 DEF CV
          <5>5. NewerConfig(CV(n), CV(u)) BY <4>6, <4>4a, <3>1, NewerConfigEquivalence
          <5>6. NewerConfig(CV(n)', CV(u))
            BY <1>0, <2>ok, <4>4a, <3>1, <5>5, <5>1, NewerConfigMonotoneLeft
          <5>7. NewerConfig(CV(n)', CV(s)') BY <5>4, <5>6
          <5>8. (\/ configTerm[n] > configTerm[s]
                  \/ /\ configTerm[n] = configTerm[s]
                     /\ configVersion[n] > configVersion[s])'
            BY <5>7 DEF NewerConfig, CV
          <5>9. IsNewerConfig(n, s)' BY <5>8 DEF IsNewerConfig
          <5>10. IsNewerOrEqualConfig(u, s)
            BY <2>ok, <3>1, <3>6, SendConfigMakesRecipientNewerOrEqual
          <5>11. NewerConfig(CV(n), CV(s))
            PROOF
              <6>1. CASE /\ configTerm[u] = configTerm[s]
                         /\ configVersion[u] = configVersion[s]
                <7>. QED BY <5>5, <6>1 DEF NewerConfig, CV
              <6>2. CASE IsNewerConfig(u, s)
                <7>1. NewerConfig(CV(u), CV(s))
                  BY <6>2, <3>2, NewerConfigEquivalence
                <7>2. CV(n) \in [1..2 -> Nat] BY <2>ok, <4>4a DEF CV, TypeOK
                <7>3. CV(u) \in [1..2 -> Nat] BY <2>ok, <3>1 DEF CV, TypeOK
                <7>4. CV(s) \in [1..2 -> Nat] BY <2>ok, <3>2 DEF CV, TypeOK
                <7>. QED BY <5>5, <7>1, <7>2, <7>3, <7>4, NewerConfigTransitiveRaw
              <6>. QED BY <5>10, <6>1, <6>2 DEF IsNewerOrEqualConfig
          <5>12. IsNewerConfig(n, s)
            BY <5>11, <4>4a, <3>2, NewerConfigEquivalence
          <5>13. WITNESS n \in Q
          <5>. QED BY <5>12
        <4>. QED BY <4>4, <4>5, <4>6
      <3>. QED BY <3>5, <3>6
    <2>3. CASE BecomeLeaderAction
      <3>1. PICK p \in Server : \E Q \in Quorums(config[p]) : BecomeLeader(p, Q) BY <2>3
      <3>2. PICK pQ \in Quorums(config[p]) : BecomeLeader(p, pQ) BY <3>1
      <3>3. TAKE s \in Server
      <3>4. TAKE t \in Server
      <3>5. TAKE Q \in QuorumsAt(s)'
      <3>6. Q \in Quorums(config'[s]) BY <3>5 DEF QuorumsAt
      <3>7. CASE s # p
        <4>0. config'[s] = config[s] BY <3>2, <3>7, BecomeLeaderConfigUnchangedAt
        <4>1. Q \in Quorums(config[s]) BY <3>6, <4>0
        <4>2. CASE t \in pQ
          <5>1. CASE s \in ActiveConfigSet
            <6>1. Q \in QuorumsAt(s) BY <4>1 DEF QuorumsAt
            <6>2. PICK n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s)
              BY <3>3, <3>4, <6>1 DEF IndAuto, StrConj_10
            <6>3. WITNESS n \in Q
            <6>. QED BY <6>2
          <5>2. CASE ConfigDisabled(s)
            <6>1. Q \in QuorumsAt(s) BY <4>1 DEF QuorumsAt
            <6>2. Q \in Quorums(config[s]) BY <6>1 DEF QuorumsAt
            <6>3. PICK n \in Q : NewerConfig(CV(n), CV(s)) BY <5>2, <6>2 DEF ConfigDisabled
            <6>4. \A x \in Server : NewerOrEqualConfig(CV(x)', CV(x))
              BY <2>ok, <2>3, ConfigsIncreaseMonotonically
            <6>4a. Q \in SUBSET Server BY <2>ok, <6>2, QuorumsAreServerSubsets
            <6>4b. n \in Server BY <6>3, <6>4a
            <6>5. NewerOrEqualConfig(CV(n)', CV(n)) BY <6>4, <6>4b
            <6>6. CV(s)' = CV(s) BY <3>2, <3>7, BecomeLeaderCVUnchangedAt
            <6>7. NewerConfig(CV(n)', CV(s))
              BY <1>0, <2>ok, <3>3, <6>3, <6>4b, <6>5, NewerConfigMonotoneLeft
            <6>8. NewerConfig(CV(n)', CV(s)') BY <6>6, <6>7
            <6>9. (\/ configTerm[n] > configTerm[s]
                    \/ /\ configTerm[n] = configTerm[s]
                       /\ configVersion[n] > configVersion[s])'
              BY <6>8 DEF NewerConfig, CV
            <6>10. IsNewerConfig(n, s)' BY <6>9 DEF IsNewerConfig
            <6>11. (currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s))'
              BY <6>4b, <3>3, <3>4, <6>10, NewerConfigDisjImpliesPrimedWitness
            <6>12. IsNewerConfig(n, s) BY <6>3, <6>4b, <3>3, NewerConfigEquivalence
            <6>13. currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <6>12
            <6>14. WITNESS n \in Q
            <6>. QED BY <6>3, <6>13
          <5>. QED BY <5>1, <5>2 DEF ActiveConfigSet
        <4>3. CASE t \notin pQ
          <5>1. PICK n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <3>3, <3>4, <4>1 DEF IndAuto, StrConj_10, QuorumsAt
          <5>2. WITNESS n \in Q
          <5>. QED BY <5>1
        <4>. QED BY <4>2, <4>3
      <3>8. CASE s = p
        <4>0. config'[p] = config[p] BY <3>2, BecomeLeaderConfigUnchangedAt
        <4>0a. Q \in Quorums(config'[p]) BY <3>6, <3>8
        <4>1. Q \in Quorums(config[p]) BY <4>0, <4>0a
        <4>1a. config[p] \in SUBSET Server BY <2>ok, <3>1 DEF TypeOK
        <4>2. PICK n \in Q : n \in pQ BY <3>2, <4>1, <4>1a, ConfigQuorumsOverlap DEF QuorumsOverlap
        <4>3. CASE t \in pQ
          <5>1. Q \in QuorumsAt(s) BY <3>8, <4>1 DEF QuorumsAt
          <5>2. PICK m \in Q : currentTerm[m] >= currentTerm[t] \/ IsNewerConfig(m, s)
            BY <3>3, <3>4, <5>1 DEF IndAuto, StrConj_10
          <5>3. WITNESS m \in Q
          <5>. QED BY <5>2
        <4>4. CASE t \notin pQ
          <5>1. Q \in QuorumsAt(s) BY <3>8, <4>1 DEF QuorumsAt
          <5>2. PICK m \in Q : currentTerm[m] >= currentTerm[t] \/ IsNewerConfig(m, s)
            BY <3>3, <3>4, <5>1 DEF IndAuto, StrConj_10
          <5>3. WITNESS m \in Q
          <5>. QED BY <5>2
        <4>. QED BY <4>3, <4>4
      <3>9. s # p \/ s = p OBVIOUS
      <3>. QED BY <3>7, <3>8, <3>9
    <2>4. CASE UpdateTermsAction
      <3>1. PICK u, v \in Server : UpdateTerms(u, v) BY <2>4
      <3>2. TAKE s \in Server
      <3>3. TAKE t \in Server
      <3>4. TAKE Q \in QuorumsAt(s)'
      <3>5. Q \in Quorums(config'[s]) BY <3>4 DEF QuorumsAt
      <3>5a. Q \in Quorums(config[s]) BY <3>1, <3>5 DEF UpdateTerms, Quorums
      <3>5b. TypeOK BY DEF IndAuto
      <3>5c. Q \in SUBSET Server BY <3>5b, <3>2, <3>5a, QuorumsAreServerSubsets
      <3>6. CASE t = v
        <4>1. PICK n \in Q : currentTerm[n] >= currentTerm[u] \/ IsNewerConfig(n, s) BY <3>2, <3>5a, <3>6 DEF IndAuto, StrConj_10, QuorumsAt
        <4>2. CASE currentTerm[n] >= currentTerm[u]
          <5>1. n \in Server BY <4>1, <3>5c
          <5>2. currentTerm'[n] >= currentTerm[n] BY <3>1, <5>1, UpdateTermsCurrentTermMonotone
          <5>3. currentTerm'[t] = currentTerm[u]
            <6>1. currentTerm' = [currentTerm EXCEPT ![v] = currentTerm[u]]
              BY <3>1 DEF UpdateTerms, UpdateTermsExpr
            <6>2. currentTerm \in [Server -> Nat] BY <3>5b DEF TypeOK
            <6>3. v \in DOMAIN currentTerm BY <6>2
            <6>4. [currentTerm EXCEPT ![v] = currentTerm[u]][v] = currentTerm[u]
              BY <6>3, ExceptAtSame
            <6>5. currentTerm'[v] = currentTerm[u] BY <6>1, <6>4
            <6>. QED BY <3>6, <6>5
          <5>4. currentTerm'[n] >= currentTerm'[t]
            <6>1. currentTerm' = [currentTerm EXCEPT ![v] = currentTerm[u]]
              BY <3>1 DEF UpdateTerms, UpdateTermsExpr
            <6>2. currentTerm \in [Server -> Nat] BY <3>5b DEF TypeOK
            <6>3. v \in DOMAIN currentTerm BY <6>2
            <6>4. n \in DOMAIN currentTerm BY <5>1, <6>2
            <6>5. CASE n = v
              <7>1. [currentTerm EXCEPT ![v] = currentTerm[u]][v] = currentTerm[u]
                BY <6>3, ExceptAtSame
              <7>2. currentTerm'[v] = currentTerm[u] BY <6>1, <7>1
              <7>3. currentTerm'[n] = currentTerm[u] BY <6>5, <7>2
              <7>4. currentTerm[u] \in Nat BY <3>1, <6>2
              <7>5. currentTerm[u] >= currentTerm[u] BY <7>4, Z3
              <7>. QED BY <5>3, <7>3, <7>5
            <6>6. CASE n # v
              <7>1. [currentTerm EXCEPT ![v] = currentTerm[u]][n] = currentTerm[n]
                BY <6>3, <6>4, <6>6, ExceptAtOther
              <7>2. currentTerm'[n] = currentTerm[n] BY <6>1, <7>1
              <7>. QED BY <4>2, <5>3, <7>2, Z3
            <6>7. n = v \/ n # v OBVIOUS
            <6>. QED BY <6>5, <6>6, <6>7
          <5>5. (currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s))' BY <5>4
          <5>6. currentTerm[n] \in Nat /\ currentTerm[u] \in Nat /\ currentTerm[t] \in Nat
            BY <3>5b, <3>1, <3>3, <5>1 DEF TypeOK
          <5>7. currentTerm[u] > currentTerm[t] BY <3>1, <3>6 DEF UpdateTerms, UpdateTermsExpr
          <5>8. currentTerm[n] >= currentTerm[t] BY <4>2, <5>6, <5>7, Z3
          <5>9. currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <5>8
          <5>10. WITNESS n \in Q
          <5>. QED BY <5>9
        <4>3. CASE IsNewerConfig(n, s)
          <5>1. IsNewerConfig(n, s)' BY <3>1, <4>3 DEF UpdateTerms, UpdateTermsExpr, IsNewerConfig
          <5>2. (currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s))' BY <5>1
          <5>3. IsNewerConfig(n, s) BY <4>3
          <5>4. currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <5>3
          <5>5. WITNESS n \in Q
          <5>. QED BY <5>4
        <4>4. currentTerm[n] >= currentTerm[u] \/ IsNewerConfig(n, s) BY <4>1
        <4>. QED BY <4>2, <4>3, <4>4
      <3>7. CASE t # v
        <4>1. PICK n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <3>2, <3>5a, <3>7 DEF IndAuto, StrConj_10, QuorumsAt
        <4>2. CASE currentTerm[n] >= currentTerm[t]
          <5>1. n \in Server BY <4>1, <3>5c
          <5>2. currentTerm'[n] >= currentTerm[n] BY <3>1, <5>1, UpdateTermsCurrentTermMonotone
          <5>3. currentTerm'[t] = currentTerm[t] BY <3>1, <3>7, UpdateTermsCurrentTermUnchangedAt
          <5>4. UpdateTermsAction BY <3>1 DEF UpdateTermsAction
          <5>5. TypeOK' BY <3>5b, <5>4, TypeOKAndNext
          <5>6. currentTerm'[n] \in Nat /\ currentTerm[n] \in Nat /\ currentTerm[t] \in Nat
            BY <5>1, <3>3, <3>5b, <5>5 DEF TypeOK
          <5>7. currentTerm'[n] >= currentTerm[t] BY <5>2, <4>2, <5>6, NatGeTrans
          <5>8. currentTerm'[n] >= currentTerm'[t] BY <5>3, <5>6, <5>7, Z3
          <5>9. currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <4>2
          <5>10. WITNESS n \in Q
          <5>. QED BY <5>9
        <4>3. CASE IsNewerConfig(n, s)
          <5>1. IsNewerConfig(n, s)' BY <3>1, <4>3 DEF UpdateTerms, UpdateTermsExpr, IsNewerConfig
          <5>2. currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <4>3
          <5>3. WITNESS n \in Q
          <5>. QED BY <5>2
        <4>4. currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <4>1
        <4>. QED BY <4>2, <4>3, <4>4
      <3>. QED BY <3>6, <3>7
    <2>5. ReconfigAction \/ SendConfigAction \/ BecomeLeaderAction \/ UpdateTermsAction BY DEF Next
    <2>. QED BY <2>5, <2>1, <2>2, <2>3, <2>4
  <1>13. (\A s, t \in Server : \A Q \in QuorumsAt(s) : \E n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s))'
    <2>ok. TypeOK BY DEF IndAuto
    <2>1. CASE ReconfigAction
      <3>1. PICK p \in Server, newConfig \in SUBSET Server : Reconfig(p, newConfig) BY <2>1
      <3>2. TAKE s \in Server
      <3>3. TAKE t \in Server
      <3>4. TAKE Q \in QuorumsAt(s)'
      <3>5. CASE s # p
        <4>1. config' = [config EXCEPT ![p] = newConfig] BY <3>1 DEF Reconfig
        <4>2. config \in [Server -> SUBSET Server] BY <2>ok DEF TypeOK
        <4>3. p \in DOMAIN config /\ s \in DOMAIN config BY <4>2
        <4>4. [config EXCEPT ![p] = newConfig][s] = config[s] BY <3>5, <4>3, ExceptAtOther
        <4>5. config'[s] = config[s] BY <4>1, <4>4
        <4>6. Q \in Quorums(config'[s]) BY <3>4 DEF QuorumsAt
        <4>7. Q \in Quorums(config[s]) BY <4>5, <4>6
        <4>8. PICK n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <4>7 DEF IndAuto, StrConj_10, QuorumsAt
        <4>9. CASE currentTerm[n] >= currentTerm[t]
          <5>1. TypeOK BY DEF IndAuto
          <5>2. n \in Server BY <4>7, <4>8, <5>1 DEF Quorums, TypeOK
          <5>3. currentTerm'[n] = currentTerm[n] BY <3>1, <5>2, ReconfigCurrentTermUnchangedAt
          <5>4. currentTerm'[t] = currentTerm[t] BY <3>1, ReconfigCurrentTermUnchangedAt
          <5>5. currentTerm'[n] >= currentTerm'[t] BY <4>9, <5>3, <5>4
          <5>6. WITNESS n \in Q
          <5>. QED BY <4>8, <5>5
        <4>10. CASE IsNewerConfig(n, s)
          <5>1. TypeOK BY DEF IndAuto
          <5>2. n \in Server BY <4>7, <4>8, <5>1 DEF Quorums, TypeOK
          <5>3. NewerOrEqualConfig(CV(n)', CV(n))
            BY <5>1, <3>1, <5>2, ReconfigImpliesNewerOrEqualConfig
          <5>4. NewerConfig(CV(n), CV(s)) BY <4>10, <5>2, <3>2, NewerConfigEquivalence
          <5>5. CV(s)' = CV(s) BY <5>1, <3>1, <3>5, ReconfigCVUnchangedAt
          <5>6. NewerConfig(CV(n)', CV(s))
            BY <1>0, <2>ok, <5>2, <3>2, <5>4, <5>3, NewerConfigMonotoneLeft
          <5>7. NewerConfig(CV(n)', CV(s)') BY <5>5, <5>6
          <5>8. (\/ configTerm[n] > configTerm[s]
                  \/ /\ configTerm[n] = configTerm[s]
                     /\ configVersion[n] > configVersion[s])'
            BY <5>7 DEF NewerConfig, CV
          <5>9. IsNewerConfig(n, s)' BY <5>8 DEF IsNewerConfig
          <5>10. WITNESS n \in Q
          <5>. QED BY <4>8, <5>9
        <4>. QED BY <4>8, <4>9, <4>10
      <3>6. CASE s = p
        <4>1. PICK pQ \in Quorums(config[p]) : \A n \in pQ : currentTerm[n] = currentTerm[p] BY <3>1 DEF Reconfig, ConfigIsCommitted, QuorumsAt
        <4>2. config'[p] = newConfig BY <2>ok, <3>1, ReconfigConfigAtPrimary
        <4>3. Q \in Quorums(config'[p]) BY <3>4, <3>6 DEF QuorumsAt
        <4>4. Q \in Quorums(newConfig) BY <4>2, <4>3
        <4>5. QuorumsOverlap(config[p], newConfig) BY <3>1 DEF Reconfig
        <4>6. PICK n \in Q : n \in pQ BY <4>1, <4>4, <4>5 DEF QuorumsOverlap
        <4>7. TypeOK BY DEF IndAuto
        <4>8. n \in Server BY <4>1, <4>6, <4>7 DEF Quorums, TypeOK
        <4>9. currentTerm[n] = currentTerm[p] BY <4>1, <4>6
        <4>10. \A x \in Server : currentTerm[p] >= currentTerm[x]
          BY <3>1, ReconfigImpliesCurrentTermGreaterThanCurrentTerms DEF IndAuto
        <4>11. currentTerm[p] >= currentTerm[t] BY <3>3, <4>10
        <4>12. currentTerm[n] >= currentTerm[t] BY <4>9, <4>11
        <4>13. currentTerm'[n] = currentTerm[n] BY <3>1, <4>8, ReconfigCurrentTermUnchangedAt
        <4>14. currentTerm'[t] = currentTerm[t] BY <3>1, ReconfigCurrentTermUnchangedAt
        <4>15. currentTerm'[n] >= currentTerm'[t] BY <4>12, <4>13, <4>14
        <4>16. WITNESS n \in Q
        <4>. QED BY <4>15
      <3>. QED BY <3>5, <3>6
    <2>2. CASE SendConfigAction
      <3>1. PICK u, v \in Server : SendConfig(u, v) BY <2>2 DEF SendConfigAction
      <3>2. TAKE s \in Server
      <3>3. TAKE t \in Server
      <3>4. TAKE Q \in QuorumsAt(s)'
      <3>5. CASE s # v
        <4>1. TypeOK BY DEF IndAuto
        <4>2. \A x \in Server : x # v => config'[x] = config[x]
          BY <4>1, <3>1, SendConfigConfigOutsideRecipient
        <4>3. config'[s] = config[s] BY <3>2, <3>5, <4>2
        <4>4. Q \in Quorums(config[s]) BY <3>4, <4>3 DEF QuorumsAt
        <4>5. PICK n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <4>4 DEF IndAuto, StrConj_10, QuorumsAt
        <4>5a. n \in Server BY <4>1, <4>4, <4>5 DEF Quorums, TypeOK
        <4>6. CASE currentTerm[n] >= currentTerm[t]
          <5>1. currentTerm'[n] = currentTerm[n] BY <3>1, <4>5a, SendConfigCurrentTermUnchangedAt
          <5>2. currentTerm'[t] = currentTerm[t] BY <3>1, SendConfigCurrentTermUnchangedAt
          <5>3. currentTerm'[n] >= currentTerm'[t] BY <4>6, <5>1, <5>2
          <5>4. WITNESS n \in Q
          <5>. QED BY <4>5, <5>3
        <4>7. CASE IsNewerConfig(n, s)
          <5>1. NewerOrEqualConfig(CV(n)', CV(n)) BY <2>ok, <3>1, <4>5a, SendConfigCVMonotoneAt
          <5>2. configTerm'[s] = configTerm[s]
            BY <2>ok, <3>1, <3>2, <3>5, SendConfigConfigTermOutsideRecipient
          <5>3. configVersion'[s] = configVersion[s]
            BY <2>ok, <3>1, <3>2, <3>5, SendConfigConfigVersionOutsideRecipient
          <5>4. CV(s)' = CV(s) BY <5>2, <5>3 DEF CV
          <5>5. NewerConfig(CV(n), CV(s)) BY <4>7, <4>5a, <3>2, NewerConfigEquivalence
          <5>6. NewerConfig(CV(n)', CV(s))
            BY <1>0, <2>ok, <4>5a, <3>2, <5>5, <5>1, NewerConfigMonotoneLeft
          <5>7. NewerConfig(CV(n)', CV(s)') BY <5>4, <5>6
          <5>8. (\/ configTerm[n] > configTerm[s]
                  \/ /\ configTerm[n] = configTerm[s]
                     /\ configVersion[n] > configVersion[s])'
            BY <5>7 DEF NewerConfig, CV
          <5>9. IsNewerConfig(n, s)' BY <5>8 DEF IsNewerConfig
          <5>10. WITNESS n \in Q
          <5>. QED BY <4>5, <5>9
        <4>. QED BY <4>5, <4>6, <4>7
      <3>6. CASE s = v
        <4>1. \A Q_0 \in Quorums(config[u]) : \E n \in Q_0 : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, u)
          BY <3>1 DEF IndAuto, StrConj_10, QuorumsAt
        <4>2. config'[s] = config[u] BY <2>ok, <3>1, <3>6, SendConfigConfigAtRecipient
        <4>3. Q \in Quorums(config[u]) BY <3>4, <4>2 DEF QuorumsAt
        <4>4. PICK n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, u) BY <4>1, <4>3
        <4>4a. n \in Server BY <4>3, <4>4 DEF Quorums, TypeOK
        <4>5. CASE currentTerm[n] >= currentTerm[t]
          <5>1. currentTerm'[n] = currentTerm[n] BY <3>1, <4>4a, SendConfigCurrentTermUnchangedAt
          <5>2. currentTerm'[t] = currentTerm[t] BY <3>1, SendConfigCurrentTermUnchangedAt
          <5>3. currentTerm'[n] >= currentTerm'[t] BY <4>5, <5>1, <5>2
          <5>4. (currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s))'
            BY <4>4a, <3>2, <3>3, <5>3, CurrentTermDisjImpliesPrimedWitness
          <5>5. WITNESS n \in Q
          <5>. QED BY <5>4
        <4>6. CASE IsNewerConfig(n, u)
          <5>1. NewerOrEqualConfig(CV(n)', CV(n)) BY <2>ok, <3>1, <4>4a, SendConfigCVMonotoneAt
          <5>2. configTerm'[s] = configTerm[u] BY <3>1, <3>6, SendConfigConfigTermAtRecipient
          <5>3. configVersion'[s] = configVersion[u] BY <3>1, <3>6, SendConfigConfigVersionAtRecipient
          <5>4. CV(s)' = CV(u) BY <5>2, <5>3 DEF CV
          <5>5. NewerConfig(CV(n), CV(u)) BY <4>6, <4>4a, <3>1, NewerConfigEquivalence
          <5>6. NewerConfig(CV(n)', CV(u))
            BY <1>0, <2>ok, <4>4a, <3>1, <5>5, <5>1, NewerConfigMonotoneLeft
          <5>7. NewerConfig(CV(n)', CV(s)') BY <5>4, <5>6
          <5>8. (\/ configTerm[n] > configTerm[s]
                  \/ /\ configTerm[n] = configTerm[s]
                     /\ configVersion[n] > configVersion[s])'
            BY <5>7 DEF NewerConfig, CV
          <5>9. IsNewerConfig(n, s)' BY <5>8 DEF IsNewerConfig
          <5>10. IsNewerOrEqualConfig(u, s)
            BY <2>ok, <3>1, <3>6, SendConfigMakesRecipientNewerOrEqual
          <5>11. NewerConfig(CV(n), CV(s))
            PROOF
              <6>1. CASE /\ configTerm[u] = configTerm[s]
                         /\ configVersion[u] = configVersion[s]
                <7>. QED BY <5>5, <6>1 DEF NewerConfig, CV
              <6>2. CASE IsNewerConfig(u, s)
                <7>1. NewerConfig(CV(u), CV(s))
                  BY <6>2, <3>2, NewerConfigEquivalence
                <7>2. CV(n) \in [1..2 -> Nat] BY <2>ok, <4>4a DEF CV, TypeOK
                <7>3. CV(u) \in [1..2 -> Nat] BY <2>ok, <3>1 DEF CV, TypeOK
                <7>4. CV(s) \in [1..2 -> Nat] BY <2>ok, <3>2 DEF CV, TypeOK
                <7>. QED BY <5>5, <7>1, <7>2, <7>3, <7>4, NewerConfigTransitiveRaw
              <6>. QED BY <5>10, <6>1, <6>2 DEF IsNewerOrEqualConfig
          <5>12. IsNewerConfig(n, s) BY <5>11 DEF IsNewerConfig, NewerConfig, CV
          <5>13. IsNewerConfig(n, s)' BY <5>8 DEF IsNewerConfig
          <5>14. WITNESS n \in Q
          <5>. QED BY <5>13
        <4>. QED BY <4>4, <4>5, <4>6
      <3>. QED BY <3>5, <3>6
    <2>3. CASE BecomeLeaderAction
      <3>1. PICK p \in Server : \E Q \in Quorums(config[p]) : BecomeLeader(p, Q) BY <2>3
      <3>2. PICK pQ \in Quorums(config[p]) : BecomeLeader(p, pQ) BY <3>1
      <3>3. TAKE s \in Server
      <3>4. TAKE t \in Server
      <3>5. TAKE Q \in QuorumsAt(s)'
      <3>6. Q \in Quorums(config'[s]) BY <3>5 DEF QuorumsAt
      <3>7. CASE s # p
        <4>0. config'[s] = config[s] BY <3>2, <3>7, BecomeLeaderConfigUnchangedAt
        <4>1. Q \in Quorums(config[s]) BY <3>6, <4>0
        <4>2. CASE t \in pQ
          <5>1. CASE s \in ActiveConfigSet
            <6>1. p \in ActiveConfigSet
              BY <2>ok, <3>1, <3>2, ElectedLeadersInActiveConfigSet
            <6>2. QuorumsOverlap(config[s], config[p])
              BY <5>1, <6>1 DEF IndAuto, StrConj_8, ActiveConfigSet
            <6>3. PICK m \in Q : m \in pQ BY <4>1, <3>2, <6>2 DEF QuorumsOverlap
            <6>4. Q \in SUBSET Server BY <2>ok, <4>1, QuorumsAreServerSubsets
            <6>5. m \in Server BY <6>3, <6>4
            <6>6. currentTerm' = [x \in Server |-> IF x \in pQ THEN currentTerm[p] + 1 ELSE currentTerm[x]]
              BY <3>2 DEF BecomeLeader
            <6>7. [x \in Server |-> IF x \in pQ THEN currentTerm[p] + 1 ELSE currentTerm[x]][m]
                    = currentTerm[p] + 1
              BY <6>3, <6>5
            <6>8. currentTerm'[m] = currentTerm[p] + 1 BY <6>6, <6>7
            <6>9. [x \in Server |-> IF x \in pQ THEN currentTerm[p] + 1 ELSE currentTerm[x]][t]
                    = currentTerm[p] + 1
              BY <4>2, <3>4
            <6>10. currentTerm'[t] = currentTerm[p] + 1 BY <6>6, <6>9
            <6>11. currentTerm[p] \in Nat BY <2>ok DEF TypeOK
            <6>12. currentTerm'[m] >= currentTerm'[t] BY <6>8, <6>10, <6>11, Z3
            <6>13. (currentTerm[m] >= currentTerm[t] \/ IsNewerConfig(m, s))'
              BY <6>5, <3>3, <3>4, <6>12, CurrentTermDisjImpliesPrimedWitness
            <6>14. WITNESS m \in Q
            <6>. QED BY <6>13
          <5>2. CASE ConfigDisabled(s)
            <6>1. Q \in QuorumsAt(s) BY <4>1 DEF QuorumsAt
            <6>2. Q \in Quorums(config[s]) BY <6>1 DEF QuorumsAt
            <6>3. PICK n \in Q : NewerConfig(CV(n), CV(s)) BY <5>2, <6>2 DEF ConfigDisabled
            <6>4. \A x \in Server : NewerOrEqualConfig(CV(x)', CV(x))
              BY <2>ok, <2>3, ConfigsIncreaseMonotonically
            <6>4a. Q \in SUBSET Server BY <2>ok, <6>2, QuorumsAreServerSubsets
            <6>4b. n \in Server BY <6>3, <6>4a
            <6>5. NewerOrEqualConfig(CV(n)', CV(n)) BY <6>4, <6>4b
            <6>6. CV(s)' = CV(s) BY <3>2, <3>7, BecomeLeaderCVUnchangedAt
            <6>7. NewerConfig(CV(n)', CV(s))
              BY <1>0, <2>ok, <3>3, <6>3, <6>4b, <6>5, NewerConfigMonotoneLeft
            <6>8. NewerConfig(CV(n)', CV(s)') BY <6>6, <6>7
            <6>9. (\/ configTerm[n] > configTerm[s]
                    \/ /\ configTerm[n] = configTerm[s]
                       /\ configVersion[n] > configVersion[s])'
              BY <6>8 DEF NewerConfig, CV
            <6>10. IsNewerConfig(n, s)' BY <6>9 DEF IsNewerConfig
            <6>11. (currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s))'
              BY <6>4b, <3>3, <3>4, <6>10, NewerConfigDisjImpliesPrimedWitness
            <6>12. WITNESS n \in Q
            <6>. QED BY <6>11
          <5>. QED BY <5>1, <5>2 DEF ActiveConfigSet
        <4>3. CASE t \notin pQ
          <5>1. PICK n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <3>3, <3>4, <4>1 DEF IndAuto, StrConj_10, QuorumsAt
          <5>2. Q \in SUBSET Server BY <2>ok, <4>1, QuorumsAreServerSubsets
          <5>3. n \in Server BY <5>1, <5>2
          <5>4. CASE currentTerm[n] >= currentTerm[t]
            <6>1. \A x \in Server : currentTerm'[x] >= currentTerm[x]
              BY <2>ok, <3>2, BecomeLeaderCurrentTermMonotone
            <6>2. currentTerm'[n] >= currentTerm[n] BY <5>3, <6>1
            <6>3. currentTerm'[t] = currentTerm[t] BY <3>2, <3>4, <4>3, BecomeLeaderCurrentTermUnchangedAt
            <6>4. BecomeLeaderAction BY <3>2 DEF BecomeLeaderAction
            <6>5. TypeOK' BY <2>ok, <6>4, TypeOKAndNext
            <6>6. currentTerm'[n] \in Nat /\ currentTerm[n] \in Nat /\ currentTerm[t] \in Nat
              BY <5>3, <3>4, <2>ok, <6>5 DEF TypeOK
            <6>7. currentTerm'[n] >= currentTerm[t] BY <6>2, <5>4, <6>6, NatGeTrans
            <6>8. currentTerm'[n] >= currentTerm'[t] BY <6>3, <6>6, <6>7, Z3
            <6>9. (currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s))'
              BY <5>3, <3>3, <3>4, <6>8, CurrentTermDisjImpliesPrimedWitness
            <6>10. WITNESS n \in Q
            <6>. QED BY <6>9
          <5>5. CASE IsNewerConfig(n, s)
            <6>1. \A x \in Server : NewerOrEqualConfig(CV(x)', CV(x))
              BY <2>ok, <2>3, ConfigsIncreaseMonotonically
            <6>2. NewerOrEqualConfig(CV(n)', CV(n)) BY <5>3, <6>1
            <6>3. CV(s)' = CV(s) BY <3>2, <3>7, BecomeLeaderCVUnchangedAt
            <6>4. NewerConfig(CV(n), CV(s)) BY <5>5, <5>3, <3>3, NewerConfigEquivalence
            <6>5. NewerConfig(CV(n)', CV(s))
              BY <1>0, <2>ok, <5>3, <3>3, <6>4, <6>2, NewerConfigMonotoneLeft
            <6>6. NewerConfig(CV(n)', CV(s)') BY <6>3, <6>5
            <6>7. (\/ configTerm[n] > configTerm[s]
                    \/ /\ configTerm[n] = configTerm[s]
                       /\ configVersion[n] > configVersion[s])'
              BY <6>6 DEF NewerConfig, CV
            <6>8. IsNewerConfig(n, s)' BY <6>7 DEF IsNewerConfig
            <6>9. (currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s))'
              BY <5>3, <3>3, <3>4, <6>8, NewerConfigDisjImpliesPrimedWitness
            <6>10. WITNESS n \in Q
            <6>. QED BY <6>9
          <5>6. currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <5>1
          <5>. QED BY <5>4, <5>5, <5>6
        <4>. QED BY <4>2, <4>3
      <3>8. CASE s = p
        <4>0. config'[p] = config[p] BY <3>2, BecomeLeaderConfigUnchangedAt
        <4>0a. Q \in Quorums(config'[p]) BY <3>6, <3>8
        <4>1. Q \in Quorums(config[p]) BY <4>0, <4>0a
        <4>1a. config[p] \in SUBSET Server BY <2>ok, <3>1 DEF TypeOK
        <4>2. PICK n \in Q : n \in pQ BY <3>2, <4>1, <4>1a, ConfigQuorumsOverlap DEF QuorumsOverlap
        <4>3. CASE t \in pQ
          <5>1. Q \in QuorumsAt(s) BY <3>8, <4>1 DEF QuorumsAt
          <5>2. PICK m \in Q : m \in pQ BY <3>2, <4>1, <4>1a, ConfigQuorumsOverlap DEF QuorumsOverlap
          <5>3. Q \in SUBSET Server BY <2>ok, <4>1, QuorumsAreServerSubsets
          <5>4. m \in Server BY <5>2, <5>3
          <5>5. currentTerm' = [x \in Server |-> IF x \in pQ THEN currentTerm[p] + 1 ELSE currentTerm[x]]
            BY <3>2 DEF BecomeLeader
          <5>6. [x \in Server |-> IF x \in pQ THEN currentTerm[p] + 1 ELSE currentTerm[x]][m]
                  = currentTerm[p] + 1
            BY <5>2, <5>4
          <5>7. currentTerm'[m] = currentTerm[p] + 1 BY <5>5, <5>6
          <5>8. [x \in Server |-> IF x \in pQ THEN currentTerm[p] + 1 ELSE currentTerm[x]][t]
                  = currentTerm[p] + 1
            BY <4>3, <3>4
          <5>9. currentTerm'[t] = currentTerm[p] + 1 BY <5>5, <5>8
          <5>10. currentTerm[p] \in Nat BY <2>ok DEF TypeOK
          <5>11. currentTerm'[m] >= currentTerm'[t] BY <5>7, <5>9, <5>10, Z3
          <5>12. (currentTerm[m] >= currentTerm[t] \/ IsNewerConfig(m, s))'
            BY <5>4, <3>3, <3>4, <5>11, CurrentTermDisjImpliesPrimedWitness
          <5>13. WITNESS m \in Q
          <5>. QED BY <5>12
        <4>4. CASE t \notin pQ
          <5>1. Q \in SUBSET Server BY <2>ok, <4>1, QuorumsAreServerSubsets
          <5>2. PICK m \in Q : m \in pQ
            BY <3>2, <4>1, <4>1a, ConfigQuorumsOverlap DEF QuorumsOverlap
          <5>3. m \in Server BY <5>2, <5>1
          <5>4. currentTerm' = [x \in Server |-> IF x \in pQ THEN currentTerm[p] + 1 ELSE currentTerm[x]]
            BY <3>2 DEF BecomeLeader
          <5>5. [x \in Server |-> IF x \in pQ THEN currentTerm[p] + 1 ELSE currentTerm[x]][m]
                  = currentTerm[p] + 1
            BY <5>2, <5>3
          <5>6. currentTerm'[m] = currentTerm[p] + 1 BY <5>4, <5>5
          <5>7. [x \in Server |-> IF x \in pQ THEN currentTerm[p] + 1 ELSE currentTerm[x]][t]
                  = currentTerm[t]
            BY <4>4, <3>4
          <5>8. currentTerm'[t] = currentTerm[t] BY <5>4, <5>7
          <5>9. \A x \in Server : currentTerm[p] >= currentTerm[x]
            BY <2>ok, <3>1, <3>2, ElectedLeadersCurrentTermGreaterThanCurrentTerms
          <5>10. currentTerm[p] >= currentTerm[t] BY <3>4, <5>9
          <5>11. currentTerm[p] \in Nat /\ currentTerm[t] \in Nat BY <2>ok, <3>1, <3>4 DEF TypeOK
          <5>12. currentTerm[p] + 1 >= currentTerm[t] BY <5>10, <5>11, Z3
          <5>13. currentTerm'[m] >= currentTerm'[t] BY <5>6, <5>8, <5>12, Z3
          <5>14. (currentTerm[m] >= currentTerm[t] \/ IsNewerConfig(m, s))'
            BY <5>3, <3>3, <3>4, <5>13, CurrentTermDisjImpliesPrimedWitness
          <5>15. WITNESS m \in Q
          <5>. QED BY <5>14
        <4>. QED BY <4>3, <4>4
      <3>9. s # p \/ s = p OBVIOUS
      <3>. QED BY <3>7, <3>8, <3>9
    <2>4. CASE UpdateTermsAction
      <3>1. PICK u, v \in Server : UpdateTerms(u, v) BY <2>4
      <3>2. TAKE s \in Server
      <3>3. TAKE t \in Server
      <3>4. TAKE Q \in QuorumsAt(s)'
      <3>5. Q \in Quorums(config'[s]) BY <3>4 DEF QuorumsAt
      <3>5a. Q \in Quorums(config[s]) BY <3>1, <3>5 DEF UpdateTerms, Quorums
      <3>5b. TypeOK BY DEF IndAuto
      <3>5c. Q \in SUBSET Server BY <3>5b, <3>2, <3>5a, QuorumsAreServerSubsets
      <3>6. CASE t = v
        <4>1. PICK n \in Q : currentTerm[n] >= currentTerm[u] \/ IsNewerConfig(n, s) BY <3>2, <3>5a, <3>6 DEF IndAuto, StrConj_10, QuorumsAt
        <4>2. CASE currentTerm[n] >= currentTerm[u]
          <5>1. n \in Server BY <4>1, <3>5c
          <5>2. currentTerm'[n] >= currentTerm[n] BY <3>1, <5>1, UpdateTermsCurrentTermMonotone
          <5>3. currentTerm'[t] = currentTerm[u]
            <6>1. currentTerm' = [currentTerm EXCEPT ![v] = currentTerm[u]]
              BY <3>1 DEF UpdateTerms, UpdateTermsExpr
            <6>2. currentTerm \in [Server -> Nat] BY <3>5b DEF TypeOK
            <6>3. v \in DOMAIN currentTerm BY <6>2
            <6>4. [currentTerm EXCEPT ![v] = currentTerm[u]][v] = currentTerm[u]
              BY <6>3, ExceptAtSame
            <6>5. currentTerm'[v] = currentTerm[u] BY <6>1, <6>4
            <6>. QED BY <3>6, <6>5
          <5>4. currentTerm'[n] >= currentTerm'[t]
            <6>1. currentTerm' = [currentTerm EXCEPT ![v] = currentTerm[u]]
              BY <3>1 DEF UpdateTerms, UpdateTermsExpr
            <6>2. currentTerm \in [Server -> Nat] BY <3>5b DEF TypeOK
            <6>3. v \in DOMAIN currentTerm BY <6>2
            <6>4. n \in DOMAIN currentTerm BY <5>1, <6>2
            <6>5. CASE n = v
              <7>1. [currentTerm EXCEPT ![v] = currentTerm[u]][v] = currentTerm[u]
                BY <6>3, ExceptAtSame
              <7>2. currentTerm'[v] = currentTerm[u] BY <6>1, <7>1
              <7>3. currentTerm'[n] = currentTerm[u] BY <6>5, <7>2
              <7>4. currentTerm[u] \in Nat BY <3>1, <6>2
              <7>5. currentTerm[u] >= currentTerm[u] BY <7>4, Z3
              <7>. QED BY <5>3, <7>3, <7>5
            <6>6. CASE n # v
              <7>1. [currentTerm EXCEPT ![v] = currentTerm[u]][n] = currentTerm[n]
                BY <6>3, <6>4, <6>6, ExceptAtOther
              <7>2. currentTerm'[n] = currentTerm[n] BY <6>1, <7>1
              <7>. QED BY <4>2, <5>3, <7>2, Z3
            <6>7. n = v \/ n # v OBVIOUS
            <6>. QED BY <6>5, <6>6, <6>7
          <5>5. (currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s))'
            BY <5>1, <3>2, <3>3, <5>4, CurrentTermDisjImpliesPrimedWitness
          <5>6. currentTerm[n] \in Nat /\ currentTerm[u] \in Nat /\ currentTerm[t] \in Nat
            BY <3>5b, <3>1, <3>3, <5>1 DEF TypeOK
          <5>7. currentTerm[u] > currentTerm[t] BY <3>1, <3>6 DEF UpdateTerms, UpdateTermsExpr
          <5>8. currentTerm[n] >= currentTerm[t] BY <4>2, <5>6, <5>7, Z3
          <5>9. currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <5>8
          <5>10. WITNESS n \in Q
          <5>. QED BY <5>5
        <4>3. CASE IsNewerConfig(n, s)
          <5>1. IsNewerConfig(n, s)' BY <3>1, <4>3 DEF UpdateTerms, UpdateTermsExpr, IsNewerConfig
          <5>2. (currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s))' BY <5>1
          <5>3. IsNewerConfig(n, s) BY <4>3
          <5>4. currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <5>3
          <5>5. WITNESS n \in Q
          <5>. QED BY <5>2
        <4>4. currentTerm[n] >= currentTerm[u] \/ IsNewerConfig(n, s) BY <4>1
        <4>. QED BY <4>2, <4>3, <4>4
      <3>7. CASE t # v
        <4>1. PICK n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <3>2, <3>5a, <3>7 DEF IndAuto, StrConj_10, QuorumsAt
        <4>2. CASE currentTerm[n] >= currentTerm[t]
          <5>1. n \in Server BY <4>1, <3>5c
          <5>2. currentTerm'[n] >= currentTerm[n] BY <3>1, <5>1, UpdateTermsCurrentTermMonotone
          <5>3. currentTerm'[t] = currentTerm[t] BY <3>1, <3>7, UpdateTermsCurrentTermUnchangedAt
          <5>4. UpdateTermsAction BY <3>1 DEF UpdateTermsAction
          <5>5. TypeOK' BY <3>5b, <5>4, TypeOKAndNext
          <5>6. currentTerm'[n] \in Nat /\ currentTerm[n] \in Nat /\ currentTerm[t] \in Nat
            BY <5>1, <3>3, <3>5b, <5>5 DEF TypeOK
          <5>7. currentTerm'[n] >= currentTerm[t] BY <5>2, <4>2, <5>6, NatGeTrans
          <5>8. currentTerm'[n] >= currentTerm'[t] BY <5>3, <5>6, <5>7, Z3
          <5>9. (currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s))'
            BY <5>1, <3>2, <3>3, <5>8, CurrentTermDisjImpliesPrimedWitness
          <5>10. WITNESS n \in Q
          <5>. QED BY <5>9
        <4>3. CASE IsNewerConfig(n, s)
          <5>1. IsNewerConfig(n, s)' BY <3>1, <4>3 DEF UpdateTerms, UpdateTermsExpr, IsNewerConfig
          <5>2. (currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s))'
            BY <5>1, <3>2, <3>3, NewerConfigDisjImpliesPrimedWitness
          <5>3. WITNESS n \in Q
          <5>. QED BY <5>2
        <4>4. currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s) BY <4>1
        <4>. QED BY <4>2, <4>3, <4>4
      <3>. QED BY <3>6, <3>7
    <2>5. ReconfigAction \/ SendConfigAction \/ BecomeLeaderAction \/ UpdateTermsAction BY DEF Next
    <2>. QED BY <2>5, <2>1, <2>2, <2>3, <2>4
  <1>14. StrConj_10' BY <1>13 DEF StrConj_10
  <1>15. (\A s, t \in Server :
            (configTerm[s] = configTerm[t] /\ configVersion[s] = configVersion[t]) => config[s] = config[t])'
    <2>1. CASE ReconfigAction
      <3>1. PICK p \in Server, newConfig \in SUBSET Server : Reconfig(p, newConfig) BY <2>1
      <3>2. TAKE s \in Server
      <3>3. TAKE t \in Server
      <3>4. SUFFICES ASSUME configTerm'[s] = configTerm'[t], configVersion'[s] = configVersion'[t] PROVE config'[s] = config'[t] OBVIOUS
      <3>5. CASE s # p /\ t # p
        <4>1. TypeOK BY DEF IndAuto
        <4>2. configTerm' = [configTerm EXCEPT ![p] = currentTerm[p]] BY <3>1 DEF Reconfig
        <4>3. configTerm \in [Server -> Nat] BY <4>1 DEF TypeOK
        <4>4. p \in DOMAIN configTerm /\ s \in DOMAIN configTerm /\ t \in DOMAIN configTerm BY <4>3
        <4>5. [configTerm EXCEPT ![p] = currentTerm[p]][s] = configTerm[s]
          BY <3>5, <4>4, ExceptAtOther
        <4>6. [configTerm EXCEPT ![p] = currentTerm[p]][t] = configTerm[t]
          BY <3>5, <4>4, ExceptAtOther
        <4>7. configTerm'[s] = configTerm[s] BY <4>2, <4>5
        <4>8. configTerm'[t] = configTerm[t] BY <4>2, <4>6
        <4>9. configVersion' = [configVersion EXCEPT ![p] = configVersion[p] + 1] BY <3>1 DEF Reconfig
        <4>10. configVersion \in [Server -> Nat] BY <4>1 DEF TypeOK
        <4>11. p \in DOMAIN configVersion /\ s \in DOMAIN configVersion /\ t \in DOMAIN configVersion BY <4>10
        <4>12. [configVersion EXCEPT ![p] = configVersion[p] + 1][s] = configVersion[s]
          BY <3>5, <4>11, ExceptAtOther
        <4>13. [configVersion EXCEPT ![p] = configVersion[p] + 1][t] = configVersion[t]
          BY <3>5, <4>11, ExceptAtOther
        <4>14. configVersion'[s] = configVersion[s] BY <4>9, <4>12
        <4>15. configVersion'[t] = configVersion[t] BY <4>9, <4>13
        <4>16. config[s] = config[t] BY <3>4, <4>7, <4>8, <4>14, <4>15 DEF IndAuto, StrConj_11
        <4>17. config' = [config EXCEPT ![p] = newConfig] BY <3>1 DEF Reconfig
        <4>18. config \in [Server -> SUBSET Server] BY <4>1 DEF TypeOK
        <4>19. p \in DOMAIN config /\ s \in DOMAIN config /\ t \in DOMAIN config BY <4>18
        <4>20. [config EXCEPT ![p] = newConfig][s] = config[s]
          BY <3>5, <4>19, ExceptAtOther
        <4>21. [config EXCEPT ![p] = newConfig][t] = config[t]
          BY <3>5, <4>19, ExceptAtOther
        <4>22. config'[s] = config[s] BY <4>17, <4>20
        <4>23. config'[t] = config[t] BY <4>17, <4>21
        <4>. QED BY <4>16, <4>22, <4>23
      <3>6. CASE s = p /\ t = p
        <4>1. config'[p] = newConfig BY <1>0, <3>1, ReconfigConfigAtPrimary
        <4>. QED BY <3>6, <4>1
      <3>7. CASE s = p /\ t # p
        <4>1. TypeOK BY DEF IndAuto
        <4>2. state[p] = Primary BY <3>1 DEF Reconfig
        <4>3. configTerm[p] = currentTerm[p] BY <4>2 DEF IndAuto, StrConj_6
        <4>4. configTerm'[p] = currentTerm[p] BY <1>0, <3>1, ReconfigConfigTermAtPrimary
        <4>5. configTerm'[s] = currentTerm[p] BY <3>7, <4>4
        <4>6. configTerm'[t] = configTerm[t]
          BY <1>0, <3>1, <3>7, ReconfigConfigTermUnchangedAt
        <4>7. configTerm[t] = currentTerm[p] BY <3>4, <4>5, <4>6
        <4>8. configVersion' = [configVersion EXCEPT ![p] = configVersion[p] + 1] BY <3>1 DEF Reconfig
        <4>9. configVersion \in [Server -> Nat] BY <4>1 DEF TypeOK
        <4>10. p \in DOMAIN configVersion BY <4>9
        <4>11. [configVersion EXCEPT ![p] = configVersion[p] + 1][p] = configVersion[p] + 1
          BY <4>10, ExceptAtSame
        <4>12. configVersion'[p] = configVersion[p] + 1 BY <4>8, <4>11
        <4>13. configVersion'[s] = configVersion[p] + 1 BY <3>7, <4>12
        <4>14. configVersion'[t] = configVersion[t]
          BY <1>0, <3>1, <3>7, ReconfigConfigVersionUnchangedAt
        <4>15. configVersion[t] = configVersion[p] + 1 BY <3>4, <4>13, <4>14
        <4>16. \A u \in Server : configTerm[u] # configTerm[p] \/ configVersion[u] <= configVersion[p]
          BY <4>2 DEF IndAuto, StrConj_13
        <4>17. configTerm[t] = configTerm[p] BY <4>3, <4>7
        <4>18. configVersion[t] <= configVersion[p] BY <4>16, <4>17
        <4>19. configVersion[t] \in Nat /\ configVersion[p] \in Nat BY <4>9
        <4>20. FALSE BY <4>15, <4>18, <4>19, Z3
        <4>. QED BY <4>20
      <3>8. CASE s # p /\ t = p
        <4>1. TypeOK BY DEF IndAuto
        <4>2. state[p] = Primary BY <3>1 DEF Reconfig
        <4>3. configTerm[p] = currentTerm[p] BY <4>2 DEF IndAuto, StrConj_6
        <4>4. configTerm'[p] = currentTerm[p] BY <1>0, <3>1, ReconfigConfigTermAtPrimary
        <4>5. configTerm'[t] = currentTerm[p] BY <3>8, <4>4
        <4>6. configTerm'[s] = configTerm[s]
          BY <1>0, <3>1, <3>8, ReconfigConfigTermUnchangedAt
        <4>7. configTerm[s] = currentTerm[p] BY <3>4, <4>5, <4>6
        <4>8. configVersion' = [configVersion EXCEPT ![p] = configVersion[p] + 1] BY <3>1 DEF Reconfig
        <4>9. configVersion \in [Server -> Nat] BY <4>1 DEF TypeOK
        <4>10. p \in DOMAIN configVersion BY <4>9
        <4>11. [configVersion EXCEPT ![p] = configVersion[p] + 1][p] = configVersion[p] + 1
          BY <4>10, ExceptAtSame
        <4>12. configVersion'[p] = configVersion[p] + 1 BY <4>8, <4>11
        <4>13. configVersion'[t] = configVersion[p] + 1 BY <3>8, <4>12
        <4>14. configVersion'[s] = configVersion[s]
          BY <1>0, <3>1, <3>8, ReconfigConfigVersionUnchangedAt
        <4>15. configVersion[s] = configVersion[p] + 1 BY <3>4, <4>13, <4>14
        <4>16. \A u \in Server : configTerm[u] # configTerm[p] \/ configVersion[u] <= configVersion[p]
          BY <4>2 DEF IndAuto, StrConj_13
        <4>17. configTerm[s] = configTerm[p] BY <4>3, <4>7
        <4>18. configVersion[s] <= configVersion[p] BY <4>16, <4>17
        <4>19. configVersion[s] \in Nat /\ configVersion[p] \in Nat BY <4>9
        <4>20. FALSE BY <4>15, <4>18, <4>19, Z3
        <4>. QED BY <4>20
      <3>. QED BY <3>5, <3>6, <3>7, <3>8
    <2>2. CASE SendConfigAction
      <3>1. PICK u, v \in Server : SendConfig(u, v) BY <2>2 DEF SendConfigAction
      <3>2. TAKE s \in Server
      <3>3. TAKE t \in Server
      <3>4. SUFFICES ASSUME configTerm'[s] = configTerm'[t], configVersion'[s] = configVersion'[t] PROVE config'[s] = config'[t] OBVIOUS
      <3>5. CASE s # v /\ t # v
        <4>1. TypeOK BY DEF IndAuto
        <4>2. \A x \in Server : x # v => configTerm'[x] = configTerm[x]
          BY <4>1, <3>1, SendConfigConfigTermOutsideRecipient
        <4>3. configTerm'[s] = configTerm[s] BY <3>5, <4>2
        <4>4. configTerm'[t] = configTerm[t] BY <3>5, <4>2
        <4>5. \A x \in Server : x # v => configVersion'[x] = configVersion[x]
          BY <4>1, <3>1, SendConfigConfigVersionOutsideRecipient
        <4>6. configVersion'[s] = configVersion[s] BY <3>5, <4>5
        <4>7. configVersion'[t] = configVersion[t] BY <3>5, <4>5
        <4>8. config[s] = config[t] BY <3>4, <4>3, <4>4, <4>6, <4>7 DEF IndAuto, StrConj_11
        <4>9. \A x \in Server : x # v => config'[x] = config[x]
          BY <4>1, <3>1, SendConfigConfigOutsideRecipient
        <4>10. config'[s] = config[s] BY <3>5, <4>9
        <4>11. config'[t] = config[t] BY <3>5, <4>9
        <4>. QED BY <4>8, <4>10, <4>11
      <3>6. CASE s = v /\ t = v
        <4>. QED BY <3>6
      <3>7. CASE s = v /\ t # v
        <4>1. TypeOK BY DEF IndAuto
        <4>2. configTerm'[s] = configTerm[u] BY <4>1, <3>1, <3>7, SendConfigConfigTermAtRecipient
        <4>3. \A x \in Server : x # v => configTerm'[x] = configTerm[x]
          BY <4>1, <3>1, SendConfigConfigTermOutsideRecipient
        <4>4. configTerm'[t] = configTerm[t] BY <3>7, <4>3
        <4>5. configVersion'[s] = configVersion[u] BY <4>1, <3>1, <3>7, SendConfigConfigVersionAtRecipient
        <4>6. \A x \in Server : x # v => configVersion'[x] = configVersion[x]
          BY <4>1, <3>1, SendConfigConfigVersionOutsideRecipient
        <4>7. configVersion'[t] = configVersion[t] BY <3>7, <4>6
        <4>8. configTerm[t] = configTerm[u] BY <3>4, <4>2, <4>4
        <4>9. configVersion[t] = configVersion[u] BY <3>4, <4>5, <4>7
        <4>10. config[t] = config[u] BY <4>8, <4>9 DEF IndAuto, StrConj_11
        <4>11. config'[s] = config[u] BY <4>1, <3>1, <3>7, SendConfigConfigAtRecipient
        <4>12. \A x \in Server : x # v => config'[x] = config[x]
          BY <4>1, <3>1, SendConfigConfigOutsideRecipient
        <4>13. config'[t] = config[t] BY <3>7, <4>12
        <4>. QED BY <4>10, <4>11, <4>13
      <3>8. CASE s # v /\ t = v
        <4>1. TypeOK BY DEF IndAuto
        <4>2. \A x \in Server : x # v => configTerm'[x] = configTerm[x]
          BY <4>1, <3>1, SendConfigConfigTermOutsideRecipient
        <4>3. configTerm'[s] = configTerm[s] BY <3>8, <4>2
        <4>4. configTerm'[t] = configTerm[u] BY <4>1, <3>1, <3>8, SendConfigConfigTermAtRecipient
        <4>5. \A x \in Server : x # v => configVersion'[x] = configVersion[x]
          BY <4>1, <3>1, SendConfigConfigVersionOutsideRecipient
        <4>6. configVersion'[s] = configVersion[s] BY <3>8, <4>5
        <4>7. configVersion'[t] = configVersion[u] BY <4>1, <3>1, <3>8, SendConfigConfigVersionAtRecipient
        <4>8. configTerm[s] = configTerm[u] BY <3>4, <4>3, <4>4
        <4>9. configVersion[s] = configVersion[u] BY <3>4, <4>6, <4>7
        <4>10. config[s] = config[u] BY <4>8, <4>9 DEF IndAuto, StrConj_11
        <4>11. \A x \in Server : x # v => config'[x] = config[x]
          BY <4>1, <3>1, SendConfigConfigOutsideRecipient
        <4>12. config'[s] = config[s] BY <3>8, <4>11
        <4>13. config'[t] = config[u] BY <4>1, <3>1, <3>8, SendConfigConfigAtRecipient
        <4>. QED BY <4>10, <4>12, <4>13
      <3>. QED BY <3>5, <3>6, <3>7, <3>8
    <2>3. CASE BecomeLeaderAction
      <3>1. PICK p \in Server : \E Q \in Quorums(config[p]) : BecomeLeader(p, Q) BY <2>3
      <3>2. TAKE s \in Server
      <3>3. TAKE t \in Server
      <3>4. SUFFICES ASSUME configTerm'[s] = configTerm'[t], configVersion'[s] = configVersion'[t] PROVE config'[s] = config'[t] OBVIOUS
      <3>5. CASE s # p /\ t # p
        <4>1. configTerm'[s] = configTerm[s]
          BY <3>1, <3>5, BecomeLeaderConfigTermUnchangedAt
        <4>2. configTerm'[t] = configTerm[t]
          BY <3>1, <3>5, BecomeLeaderConfigTermUnchangedAt
        <4>3. configVersion'[s] = configVersion[s] BY <3>1 DEF BecomeLeader
        <4>4. configVersion'[t] = configVersion[t] BY <3>1 DEF BecomeLeader
        <4>5. config[s] = config[t] BY <3>4, <4>1, <4>2, <4>3, <4>4 DEF IndAuto, StrConj_11
        <4>6. config'[s] = config[s] BY <3>1, BecomeLeaderConfigUnchangedAt
        <4>7. config'[t] = config[t] BY <3>1, BecomeLeaderConfigUnchangedAt
        <4>. QED BY <4>5, <4>6, <4>7
      <3>6. CASE s = p /\ t = p
        <4>. QED BY <3>6
      <3>7. CASE s = p /\ t # p
        <4>1. TypeOK BY DEF IndAuto
        <4>2. configTerm'[p] = currentTerm[p] + 1
          BY <4>1, <3>1, BecomeLeaderConfigTermAtPrimary
        <4>3. configTerm'[s] = currentTerm[p] + 1 BY <3>7, <4>2
        <4>4. configTerm'[t] = configTerm[t]
          BY <4>1, <3>1, <3>7, BecomeLeaderConfigTermUnchangedAt
        <4>5. currentTerm[p] >= configTerm[t] BY <3>1, ElectedLeadersCurrentTermGreaterThanConfigTerms DEF IndAuto
        <4>6. configTerm[t] = currentTerm[p] + 1 BY <3>4, <4>3, <4>4
        <4>7. currentTerm[p] \in Nat /\ configTerm[t] \in Nat BY <4>1 DEF TypeOK
        <4>8. FALSE BY <4>5, <4>6, <4>7, Z3
        <4>. QED BY <4>8
      <3>8. CASE s # p /\ t = p
        <4>1. TypeOK BY DEF IndAuto
        <4>2. configTerm'[s] = configTerm[s]
          BY <4>1, <3>1, <3>8, BecomeLeaderConfigTermUnchangedAt
        <4>3. configTerm'[p] = currentTerm[p] + 1
          BY <4>1, <3>1, BecomeLeaderConfigTermAtPrimary
        <4>4. configTerm'[t] = currentTerm[p] + 1 BY <3>8, <4>3
        <4>5. currentTerm[p] >= configTerm[s] BY <3>1, ElectedLeadersCurrentTermGreaterThanConfigTerms DEF IndAuto
        <4>6. configTerm[s] = currentTerm[p] + 1 BY <3>4, <4>2, <4>4
        <4>7. currentTerm[p] \in Nat /\ configTerm[s] \in Nat BY <4>1 DEF TypeOK
        <4>8. FALSE BY <4>5, <4>6, <4>7, Z3
        <4>. QED BY <4>8
      <3>. QED BY <3>5, <3>6, <3>7, <3>8
    <2>4. CASE UpdateTermsAction BY <2>4 DEF StrConj_11, UpdateTerms, UpdateTermsExpr
    <2>5. ReconfigAction \/ SendConfigAction \/ BecomeLeaderAction \/ UpdateTermsAction BY DEF Next
    <2>. QED BY <2>5, <2>1, <2>2, <2>3, <2>4
  <1>16. StrConj_11' BY <1>15 DEF StrConj_11
  <1>17. (\A s \in Server : state[s] = Primary => \A t \in Server : configTerm[t] # configTerm[s] \/ configVersion[t] <= configVersion[s])'
    <2>1. TAKE s \in Server
    <2>2. SUFFICES ASSUME state'[s] = Primary
          PROVE \A t \in Server : configTerm'[t] # configTerm'[s] \/ configVersion'[t] <= configVersion'[s]
          OBVIOUS
    <2>3. CASE ReconfigAction
      <3>1. PICK p \in Server, newConfig \in SUBSET Server : Reconfig(p, newConfig) BY <2>3
      <3>2. TypeOK BY DEF IndAuto
      <3>3. state[p] = Primary BY <3>1 DEF Reconfig
      <3>4. state'[s] = state[s] BY <3>1 DEF Reconfig
      <3>5. state[s] = Primary BY <2>2, <3>4
      <3>6. CASE s # p
        <4>1. configTerm'[s] = configTerm[s]
          BY <3>2, <3>1, <3>6, ReconfigConfigTermUnchangedAt
        <4>2. configTerm[p] = currentTerm[p] BY <3>3 DEF IndAuto, StrConj_6
        <4>3. configTerm[s] = currentTerm[s] BY <3>5 DEF IndAuto, StrConj_6
        <4>4. currentTerm[p] # currentTerm[s] BY <3>3, <3>5, <3>6 DEF Safety, OnePrimaryPerTerm
        <4>5. configTerm[p] # configTerm[s] BY <4>2, <4>3, <4>4
        <4>6. configTerm'[p] = currentTerm[p] BY <3>2, <3>1, ReconfigConfigTermAtPrimary
        <4>7. TAKE t \in Server
        <4>8. CASE t = p
          <5>1. configTerm'[t] = currentTerm[p] BY <4>8, <4>6
          <5>2. configTerm[p] = currentTerm[p] BY <4>2
          <5>3. configTerm'[t] = configTerm[p] BY <5>1, <5>2
          <5>. QED BY <4>1, <4>5, <5>3
        <4>9. CASE t # p
          <5>1. configTerm'[t] = configTerm[t]
            BY <3>2, <3>1, <4>9, ReconfigConfigTermUnchangedAt
          <5>2. configVersion'[t] = configVersion[t]
            BY <3>2, <3>1, <4>9, ReconfigConfigVersionUnchangedAt
          <5>3. configVersion'[s] = configVersion[s]
            BY <3>2, <3>1, <3>6, ReconfigConfigVersionUnchangedAt
          <5>4. configTerm[t] # configTerm[s] \/ configVersion[t] <= configVersion[s]
            BY <3>5 DEF IndAuto, StrConj_13
          <5>. QED BY <4>1, <5>1, <5>2, <5>3, <5>4
        <4>. QED BY <4>7, <4>8, <4>9
      <3>7. CASE s = p
        <4>1. configTerm'[p] = currentTerm[p] BY <3>2, <3>1, ReconfigConfigTermAtPrimary
        <4>2. configVersion' = [configVersion EXCEPT ![p] = configVersion[p] + 1] BY <3>1 DEF Reconfig
        <4>3. configVersion \in [Server -> Nat] BY <3>2 DEF TypeOK
        <4>4. p \in DOMAIN configVersion BY <4>3
        <4>5. [configVersion EXCEPT ![p] = configVersion[p] + 1][p] = configVersion[p] + 1
          BY <4>4, ExceptAtSame
        <4>6. configVersion'[p] = configVersion[p] + 1 BY <4>2, <4>5
        <4>7. TAKE t \in Server
        <4>8. CASE t = p
          <5>1. configVersion'[t] = configVersion[p] + 1 BY <4>8, <4>6
          <5>2. configVersion'[s] = configVersion[p] + 1 BY <3>7, <4>6
          <5>3. configVersion'[t] <= configVersion'[s] BY <5>1, <5>2, <4>3, Z3
          <5>. QED BY <5>3
        <4>9. CASE t # p
          <5>1. configTerm'[t] = configTerm[t]
            BY <3>2, <3>1, <4>9, ReconfigConfigTermUnchangedAt
          <5>2. configVersion'[t] = configVersion[t]
            BY <3>2, <3>1, <4>9, ReconfigConfigVersionUnchangedAt
          <5>3. configTerm[t] # configTerm[p] \/ configVersion[t] <= configVersion[p]
            BY <3>3 DEF IndAuto, StrConj_13
          <5>4. configVersion'[s] = configVersion[p] + 1 BY <3>7, <4>6
          <5>5. configVersion[t] \in Nat /\ configVersion[p] \in Nat BY <4>3
          <5>6. configTerm[p] = currentTerm[p] BY <3>3 DEF IndAuto, StrConj_6
          <5>7. configTerm'[s] = configTerm[p] BY <3>7, <4>1, <5>6
          <5>8. CASE configTerm[t] # configTerm[p]
            <6>1. configTerm'[t] # configTerm'[s] BY <5>1, <5>7, <5>8
            <6>. QED BY <6>1
          <5>9. CASE configVersion[t] <= configVersion[p]
            <6>1. configVersion'[t] <= configVersion'[s] BY <5>2, <5>4, <5>5, <5>9, Z3
            <6>. QED BY <6>1
          <5>. QED BY <5>3, <5>8, <5>9
        <4>. QED BY <4>7, <4>8, <4>9
      <3>. QED BY <3>6, <3>7
    <2>4. CASE SendConfigAction
      <3>1. PICK u, v \in Server : SendConfig(u, v) BY <2>4 DEF SendConfigAction
      <3>2. CASE s = v
        <4>1. state'[v] = Secondary BY <3>1 DEF SendConfig
        <4>. QED BY <2>2, <3>2, <4>1, PrimaryAndSecondaryAreDifferent
      <3>3. CASE s # v
        <4>1. state'[s] = state[s] BY <3>1, <3>3 DEF SendConfig
        <4>2. state[s] = Primary BY <2>2, <4>1, Z3
        <4>3. TypeOK BY DEF IndAuto
        <4>4. \A n \in Server : n # v => configTerm'[n] = configTerm[n]
          BY <3>1, <4>3, SendConfigConfigTermOutsideRecipient
        <4>5. \A n \in Server : n # v => configVersion'[n] = configVersion[n]
          BY <3>1, <4>3, SendConfigConfigVersionOutsideRecipient
        <4>6. TAKE t \in Server
        <4>7. CASE t = v
          <5>1. configTerm'[v] = configTerm[u]
            BY <3>1, SendConfigConfigTermAtRecipient
          <5>2. configTerm'[s] = configTerm[s]
            BY <2>1, <3>3, <4>4
          <5>3. configVersion'[v] = configVersion[u]
            BY <3>1, SendConfigConfigVersionAtRecipient
          <5>4. configVersion'[s] = configVersion[s]
            BY <2>1, <3>3, <4>5
          <5>5. configTerm[u] # configTerm[s] \/ configVersion[u] <= configVersion[s] BY <4>2 DEF IndAuto, StrConj_13
          <5>. QED BY <4>7, <5>1, <5>2, <5>3, <5>4, <5>5
        <4>8. CASE t # v
          <5>1. configTerm'[t] = configTerm[t]
            BY <4>6, <4>8, <4>4
          <5>2. configTerm'[s] = configTerm[s]
            BY <2>1, <3>3, <4>4
          <5>3. configVersion'[t] = configVersion[t]
            BY <4>6, <4>8, <4>5
          <5>4. configVersion'[s] = configVersion[s]
            BY <2>1, <3>3, <4>5
          <5>5. configTerm[t] # configTerm[s] \/ configVersion[t] <= configVersion[s] BY <4>2 DEF IndAuto, StrConj_13
          <5>. QED BY <5>1, <5>2, <5>3, <5>4, <5>5
        <4>. QED BY <4>7, <4>8
      <3>. QED BY <3>2, <3>3
    <2>5. CASE BecomeLeaderAction
      <3>p. PICK p \in Server : \E Q \in Quorums(config[p]) : BecomeLeader(p, Q) BY <2>5
      <3>q. PICK pQ \in Quorums(config[p]) : BecomeLeader(p, pQ) BY <3>p
      <3>r. TypeOK BY DEF IndAuto
      <3>2. CASE s # p
        <4>1. state[s] = Primary
          <5>1. CASE s \in pQ
            <6>1. state'[s] = Secondary BY <3>q, <3>2, <5>1 DEF BecomeLeader
            <6>. QED BY <2>2, <6>1, PrimaryAndSecondaryAreDifferent
          <5>2. CASE s \notin pQ
            <6>1. state'[s] = state[s] BY <3>q, <5>2 DEF BecomeLeader
            <6>. QED BY <2>2, <6>1, Z3
          <5>. QED BY <5>1, <5>2
        <4>2. state'[s] = state[s]
          <5>1. CASE s \in pQ
            <6>1. state'[s] = Secondary BY <3>q, <3>2, <5>1 DEF BecomeLeader
            <6>. QED BY <2>2, <6>1, PrimaryAndSecondaryAreDifferent
          <5>2. CASE s \notin pQ
            <6>. QED BY <3>q, <5>2 DEF BecomeLeader
          <5>. QED BY <5>1, <5>2
        <4>3. state[s] = Primary BY <4>1
        <4>4. TAKE t \in Server
        <4>5. CASE t = p
          <5>1. configTerm' = [configTerm EXCEPT ![p] = currentTerm[p] + 1]
            BY <3>q DEF BecomeLeader
          <5>2. configTerm \in [Server -> Nat] BY <3>r DEF TypeOK
          <5>3. p \in DOMAIN configTerm BY <5>2
          <5>4. [configTerm EXCEPT ![p] = currentTerm[p] + 1][p] = currentTerm[p] + 1
            BY <5>3, ExceptAtSame
          <5>5. configTerm'[p] = currentTerm[p] + 1 BY <5>1, <5>4
          <5>6. configTerm'[s] = configTerm[s]
            BY <3>r, <3>q, <3>2, BecomeLeaderConfigTermUnchangedAt
          <5>7. currentTerm[p] >= configTerm[s] BY <3>q, ElectedLeadersCurrentTermGreaterThanConfigTerms DEF IndAuto
          <5>8. currentTerm[p] \in Nat /\ configTerm[s] \in Nat BY <3>r DEF TypeOK
          <5>9. configTerm'[t] = currentTerm[p] + 1 BY <4>5, <5>5
          <5>10. configTerm'[t] > configTerm'[s] BY <5>6, <5>7, <5>8, <5>9, Z3
          <5>. QED BY <5>10
        <4>6. CASE t # p
          <5>1. configTerm'[t] = configTerm[t]
            BY <3>r, <3>q, <4>6, BecomeLeaderConfigTermUnchangedAt
          <5>2. configTerm'[s] = configTerm[s]
            BY <3>r, <3>q, <3>2, BecomeLeaderConfigTermUnchangedAt
          <5>3. configVersion' = configVersion BY <3>q DEF BecomeLeader
          <5>4. configVersion'[t] = configVersion[t] BY <5>3
          <5>5. configVersion'[s] = configVersion[s] BY <5>3
          <5>6. configTerm[t] # configTerm[s] \/ configVersion[t] <= configVersion[s] BY <4>3 DEF IndAuto, StrConj_13
          <5>. QED BY <5>1, <5>2, <5>4, <5>5, <5>6
        <4>. QED BY <4>5, <4>6
      <3>3. CASE s = p
        <4>1. TAKE t \in Server
        <4>2. CASE t = p
          <5>1. configVersion' = configVersion BY <3>q DEF BecomeLeader
          <5>2. configVersion'[p] = configVersion[p] BY <5>1
          <5>3. configVersion'[t] = configVersion[p] BY <4>2, <5>2
          <5>4. configVersion'[s] = configVersion[p] BY <3>3, <5>2
          <5>5. configVersion'[t] = configVersion'[s] BY <5>3, <5>4
          <5>6. configVersion[p] \in Nat BY <3>r DEF TypeOK
          <5>7. configVersion'[t] <= configVersion'[s] BY <5>3, <5>4, <5>6, Z3
          <5>. QED BY <5>7
        <4>3. CASE t # p
          <5>1. currentTerm[p] >= configTerm[t] BY <3>q, ElectedLeadersCurrentTermGreaterThanConfigTerms DEF IndAuto
          <5>2. configTerm' = [configTerm EXCEPT ![p] = currentTerm[p] + 1]
            BY <3>q DEF BecomeLeader
          <5>3. configTerm \in [Server -> Nat] BY <3>r DEF TypeOK
          <5>4. p \in DOMAIN configTerm BY <5>3
          <5>5. [configTerm EXCEPT ![p] = currentTerm[p] + 1][p] = currentTerm[p] + 1
            BY <5>4, ExceptAtSame
          <5>6. configTerm'[p] = currentTerm[p] + 1 BY <5>2, <5>5
          <5>7. configTerm'[t] = configTerm[t]
            BY <3>r, <3>q, <4>3, BecomeLeaderConfigTermUnchangedAt
          <5>8. configTerm'[s] = currentTerm[p] + 1 BY <3>3, <5>6
          <5>9. currentTerm[p] \in Nat /\ configTerm[t] \in Nat BY <3>r DEF TypeOK
          <5>10. configTerm'[t] < configTerm'[s] BY <5>1, <5>7, <5>8, <5>9, Z3
          <5>. QED BY <5>10
        <4>. QED BY <4>2, <4>3
      <3>. QED BY <3>2, <3>3
    <2>6. CASE UpdateTermsAction
      <3>1. PICK u, v \in Server : UpdateTerms(u, v) BY <2>6
      <3>2. CASE s = v
        <4>1. TypeOK BY DEF IndAuto
        <4>2. state' = [state EXCEPT ![v] = Secondary] BY <3>1 DEF UpdateTerms, UpdateTermsExpr
        <4>3. state \in [Server -> {Secondary, Primary}] BY <4>1 DEF TypeOK
        <4>4. v \in DOMAIN state BY <4>3
        <4>5. state'[v] = [state EXCEPT ![v] = Secondary][v] BY <4>2
        <4>6. [state EXCEPT ![v] = Secondary][v] = Secondary BY <4>4, ExceptAtSame
        <4>7. state'[v] = Secondary BY <4>5, <4>6
        <4>8. state'[s] = Secondary BY <3>2, <4>7
        <4>9. FALSE BY <2>2, <4>8, PrimaryAndSecondaryAreDifferent
        <4>. QED BY <4>9
      <3>3. CASE s # v
        <4>1. state'[s] = state[s] BY <3>1, <3>3, UpdateTermsStateUnchangedAt
        <4>2. configTerm' = configTerm /\ configVersion' = configVersion BY <3>1 DEF UpdateTerms
        <4>3. state[s] = Primary BY <2>2, <4>1, Z3
        <4>4. TAKE t \in Server
        <4>5. configTerm[t] # configTerm[s] \/ configVersion[t] <= configVersion[s]
          BY <4>3 DEF IndAuto, StrConj_13
        <4>. QED BY <4>2, <4>5
      <3>. QED BY <3>2, <3>3
    <2>7. ReconfigAction \/ SendConfigAction \/ BecomeLeaderAction \/ UpdateTermsAction BY DEF Next
    <2>. QED BY <2>7, <2>3, <2>4, <2>5, <2>6
  <1>18. StrConj_13' BY <1>17 DEF StrConj_13
  <1>19. TypeOK' BY <1>0
  <1>20. Safety' BY <1>1
  <1>21. StrConj_0' BY <1>2 DEF StrConj_0
  <1>22. StrConj_5' BY <1>8
  <1>23. StrConj_6' BY <1>9 DEF StrConj_6
  <1>24. StrConj_8' BY <1>11
  <1>25. StrConj_10' BY <1>14
  <1>26. StrConj_11' BY <1>16
  <1>27. StrConj_13' BY <1>18
  <1>28. /\ TypeOK'
         /\ Safety'
         /\ StrConj_0'
         /\ StrConj_5'
         /\ StrConj_6'
         /\ StrConj_8'
         /\ StrConj_10'
         /\ StrConj_11'
         /\ StrConj_13'
    BY <1>19, <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27
  <1>. QED BY <1>28 DEF IndAuto

====
