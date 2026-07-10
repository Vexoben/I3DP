---- MODULE consensus_forall_IndProofs ----
EXTENDS consensus_forall, FiniteSetTheorems, TLAPS

\* I3DP result source:
\* outputs/benchmarks/consensus_forall.out
\* Proof uses TypeOK.

StrConj_0 ==
  \A i, j \in Node : <<i, j>> \in vote_msg => voted[i]

StrConj_1 ==
  \A i, j \in Node : <<i, j>> \in votes => <<j, i>> \in vote_msg

StrConj_2 ==
  \A n \in Node : \A v \in Value : <<n, v>> \in decided => leader[n]

StrConj_3 ==
  \A i, j, k \in Node : (<<i, j>> \in vote_msg /\ <<i, k>> \in vote_msg) => j = k

StrConj_4 ==
  \A n \in Node : leader[n] => (\E Q \in Quorum : \A v \in Q : <<n, v>> \in votes)

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ StrConj_0
  /\ StrConj_1
  /\ StrConj_2
  /\ StrConj_3
  /\ StrConj_4

ASSUME QuorumType == Quorum \subseteq SUBSET Node
ASSUME QuorumNonEmpty == \A Q \in Quorum : Q # {}
ASSUME QuorumIntersect == \A Q1, Q2 \in Quorum : Q1 \cap Q2 # {}

LEMMA LeaderUnique ==
  ASSUME IndAuto,
         NEW i \in Node,
         NEW j \in Node,
         leader[i],
         leader[j]
  PROVE i = j
<1>1. \E Q \in Quorum : \A v \in Q : <<i, v>> \in votes
  BY DEF IndAuto, StrConj_4
<1>2. PICK Qi \in Quorum : \A v \in Qi : <<i, v>> \in votes
  BY <1>1
<1>3. \E Q \in Quorum : \A v \in Q : <<j, v>> \in votes
  BY DEF IndAuto, StrConj_4
<1>4. PICK Qj \in Quorum : \A v \in Qj : <<j, v>> \in votes
  BY <1>3
<1>5. PICK x \in Node : x \in Qi /\ x \in Qj
  BY <1>2, <1>4, QuorumIntersect, QuorumType
<1>6. <<i, x>> \in votes /\ <<j, x>> \in votes
  BY <1>5, <1>2, <1>4
<1>7. <<x, i>> \in vote_msg /\ <<x, j>> \in vote_msg
  BY <1>6 DEF IndAuto, StrConj_1
<1>8. i = j
  BY <1>7 DEF IndAuto, StrConj_3
<1>9. QED
  BY <1>8

THEOREM Init => IndAuto
  <1> SUFFICES ASSUME Init
               PROVE IndAuto
    OBVIOUS
  <1>1. TypeOK
    BY DEF Init, TypeOK
  <1>2. Safety
    BY DEF Init, Safety
  <1>3. StrConj_0
    BY DEF Init, StrConj_0
  <1>4. StrConj_1
    BY DEF Init, StrConj_1
  <1>5. StrConj_2
    BY DEF Init, StrConj_2
  <1>6. StrConj_3
    BY DEF Init, StrConj_3
  <1>7. StrConj_4
    BY DEF Init, StrConj_4
  <1>8. QED
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF IndAuto

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. CASE \E i, j \in Node : SendRequestVote(i, j)
    <2>1. PICK i, j \in Node : SendRequestVote(i, j)
      BY <1>1
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, SendRequestVote
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, SendRequestVote
    <2>4. StrConj_0'
      BY <2>1, Z3 DEF IndAuto, StrConj_0, SendRequestVote
    <2>5. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, StrConj_1, SendRequestVote
    <2>6. StrConj_2'
      BY <2>1, Z3 DEF IndAuto, StrConj_2, SendRequestVote
    <2>7. StrConj_3'
      BY <2>1, Z3 DEF IndAuto, StrConj_3, SendRequestVote
    <2>8. StrConj_4'
      BY <2>1, Z3 DEF IndAuto, StrConj_4, SendRequestVote
    <2>9. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF IndAuto

  <1>2. CASE \E src, dst \in Node : SendVote(src, dst)
    <2>1. PICK src, dst \in Node : SendVote(src, dst)
      BY <1>2
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, SendVote
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, SendVote
    <2>4. StrConj_0'
      <3> SUFFICES ASSUME NEW i \in Node,
                         NEW j \in Node,
                         <<i, j>> \in vote_msg'
                   PROVE voted'[i]
        BY DEF StrConj_0
      <3>1. CASE i = src /\ j = dst
        <4>1. src \in DOMAIN voted
          BY DEF IndAuto, TypeOK
        <4>2. voted'[src] = TRUE
          BY <2>1, <4>1 DEF SendVote
        <4>3. QED
          BY <3>1, <4>2, Z3
      <3>2. CASE ~(i = src /\ j = dst)
        <4>1. <<i, j>> \in vote_msg
          BY <2>1, <3>2 DEF SendVote, Z3
        <4>2. voted[i]
          BY <4>1 DEF IndAuto, StrConj_0
        <4>3. i \in DOMAIN voted
          BY <4>2 DEF IndAuto, TypeOK
        <4>4. i # src
          BY <2>1, <4>1 DEF IndAuto, StrConj_0, SendVote, Z3
        <4>5. voted'[i] = voted[i]
          BY <2>1, <4>3, <4>4 DEF SendVote
        <4>6. QED
          BY <4>2, <4>5
      <3>3. QED
        BY <3>1, <3>2
    <2>5. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, StrConj_1, SendVote
    <2>6. StrConj_2'
      BY <2>1, Z3 DEF IndAuto, StrConj_2, SendVote
    <2>7. StrConj_3'
      <3> SUFFICES ASSUME NEW n \in Node,
                         NEW m1 \in Node,
                         NEW m2 \in Node,
                         <<n, m1>> \in vote_msg',
                         <<n, m2>> \in vote_msg'
                   PROVE m1 = m2
        BY DEF StrConj_3
      <3>1. CASE <<n, m1>> \in vote_msg /\ <<n, m2>> \in vote_msg
        BY <3>1 DEF IndAuto, StrConj_3
      <3>2. CASE <<n, m1>> = <<src, dst>> /\ <<n, m2>> \in vote_msg
        <4>1. voted[src]
          BY <3>2 DEF IndAuto, StrConj_0
        <4>2. ~voted[src]
          BY <2>1 DEF SendVote
        <4>3. FALSE
          BY <4>1, <4>2
        <4>4. QED
          BY <4>3
      <3>3. CASE <<n, m2>> = <<src, dst>> /\ <<n, m1>> \in vote_msg
        <4>1. voted[src]
          BY <3>3 DEF IndAuto, StrConj_0
        <4>2. ~voted[src]
          BY <2>1 DEF SendVote
        <4>3. FALSE
          BY <4>1, <4>2
        <4>4. QED
          BY <4>3
      <3>4. CASE <<n, m1>> = <<src, dst>> /\ <<n, m2>> = <<src, dst>>
        BY <3>4
      <3>5. QED
        BY <2>1, <3>1, <3>2, <3>3, <3>4 DEF SendVote, Z3
    <2>8. StrConj_4'
      BY <2>1, Z3 DEF IndAuto, StrConj_4, SendVote
    <2>9. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF IndAuto

  <1>3. CASE \E i, sender \in Node : RecvVote(i, sender)
    <2>1. PICK i, sender \in Node : RecvVote(i, sender)
      BY <1>3
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, RecvVote
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, RecvVote
    <2>4. StrConj_0'
      BY <2>1, Z3 DEF IndAuto, StrConj_0, RecvVote
    <2>5. StrConj_1'
      <3> SUFFICES ASSUME NEW x \in Node,
                         NEW y \in Node,
                         <<x, y>> \in votes'
                   PROVE <<y, x>> \in vote_msg'
        BY DEF StrConj_1
      <3>1. CASE x = i /\ y = sender
        <4>1. <<sender, i>> \in vote_msg
          BY <2>1 DEF RecvVote
        <4>2. vote_msg' = vote_msg
          BY <2>1 DEF RecvVote
        <4>3. QED
          BY <3>1, <4>1, <4>2, Z3
      <3>2. CASE ~(x = i /\ y = sender)
        <4>1. <<x, y>> \in votes
          BY <2>1, <3>2 DEF RecvVote, Z3
        <4>2. <<y, x>> \in vote_msg
          BY <4>1 DEF IndAuto, StrConj_1
        <4>3. vote_msg' = vote_msg
          BY <2>1 DEF RecvVote
        <4>4. QED
          BY <4>2, <4>3
      <3>3. QED
        BY <3>1, <3>2
    <2>6. StrConj_2'
      BY <2>1, Z3 DEF IndAuto, StrConj_2, RecvVote
    <2>7. StrConj_3'
      BY <2>1, Z3 DEF IndAuto, StrConj_3, RecvVote
    <2>8. StrConj_4'
      BY <2>1, Z3 DEF IndAuto, StrConj_4, RecvVote
    <2>9. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF IndAuto

  <1>4. CASE \E i \in Node : ChooseVotingQuorum(i)
    <2>1. PICK i \in Node : ChooseVotingQuorum(i)
      BY <1>4
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, ChooseVotingQuorum
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, ChooseVotingQuorum
    <2>4. StrConj_0'
      BY <2>1, Z3 DEF IndAuto, StrConj_0, ChooseVotingQuorum
    <2>5. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, StrConj_1, ChooseVotingQuorum
    <2>6. StrConj_2'
      BY <2>1, Z3 DEF IndAuto, StrConj_2, ChooseVotingQuorum
    <2>7. StrConj_3'
      BY <2>1, Z3 DEF IndAuto, StrConj_3, ChooseVotingQuorum
    <2>8. StrConj_4'
      <3> SUFFICES ASSUME NEW n \in Node,
                         leader'[n]
                   PROVE \E Q \in Quorum : \A v \in Q : <<n, v>> \in votes'
        BY DEF StrConj_4
      <3>1. leader[n]
        BY <2>1 DEF ChooseVotingQuorum
      <3>2. PICK Q \in Quorum : \A v \in Q : <<n, v>> \in votes
        BY <3>1 DEF IndAuto, StrConj_4
      <3>3. \A v \in Q : <<n, v>> \in votes'
        BY <2>1, <3>2 DEF ChooseVotingQuorum
      <3>4. QED
        BY <3>2, <3>3
    <2>9. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF IndAuto

  <1>5. CASE \E i \in Node : BecomeLeader(i)
    <2>1. PICK i \in Node : BecomeLeader(i)
      BY <1>5
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, BecomeLeader
    <2>3. Safety'
      BY <2>1, Z3 DEF IndAuto, Safety, BecomeLeader
    <2>4. StrConj_0'
      BY <2>1, Z3 DEF IndAuto, StrConj_0, BecomeLeader
    <2>5. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, StrConj_1, BecomeLeader
    <2>6. StrConj_2'
      <3> SUFFICES ASSUME NEW n \in Node,
                         NEW val \in Value,
                         <<n, val>> \in decided'
                   PROVE leader'[n]
        BY DEF StrConj_2
      <3>1. <<n, val>> \in decided
        BY <2>1 DEF BecomeLeader
      <3>2. leader[n]
        BY <3>1 DEF IndAuto, StrConj_2
      <3>3. CASE n = i
        <4>1. i \in DOMAIN leader
          BY DEF IndAuto, TypeOK
        <4>2. leader'[i] = TRUE
          BY <2>1, <4>1 DEF BecomeLeader
        <4>3. QED
          BY <3>3, <4>2, Z3
      <3>4. CASE n # i
        <4>1. n \in DOMAIN leader
          BY <3>1 DEF IndAuto, TypeOK
        <4>2. leader'[n] = leader[n]
          BY <2>1, <3>4, <4>1 DEF BecomeLeader
        <4>3. QED
          BY <3>2, <4>2
      <3>5. QED
        BY <3>3, <3>4
    <2>7. StrConj_3'
      BY <2>1, Z3 DEF IndAuto, StrConj_3, BecomeLeader
    <2>8. StrConj_4'
      <3> SUFFICES ASSUME NEW n \in Node,
                         leader'[n]
                   PROVE \E Q \in Quorum : \A v \in Q : <<n, v>> \in votes'
        BY DEF StrConj_4
      <3>1. CASE n = i
        <4>1. voting_quorum \in Quorum
          BY DEF IndAuto, TypeOK
        <4>2. \A v \in voting_quorum : <<i, v>> \in votes
          BY <2>1 DEF BecomeLeader
        <4>3. votes' = votes
          BY <2>1 DEF BecomeLeader
        <4>4. \A v \in voting_quorum : <<i, v>> \in votes'
          BY <4>2, <4>3, Z3
        <4>5. QED
          BY <3>1, <4>1, <4>4, Z3
      <3>2. CASE n # i
        <4>1. n \in DOMAIN leader
          BY DEF IndAuto, TypeOK
        <4>2. leader'[n] = leader[n]
          BY <2>1, <3>2, <4>1 DEF BecomeLeader
        <4>3. leader[n]
          BY <4>2, Z3
        <4>4. PICK Q \in Quorum : \A v \in Q : <<n, v>> \in votes
          BY <4>3 DEF IndAuto, StrConj_4
        <4>5. votes' = votes
          BY <2>1 DEF BecomeLeader
        <4>6. \A v \in Q : <<n, v>> \in votes'
          BY <4>4, <4>5, Z3
        <4>7. QED
          BY <4>4, <4>6
      <3>3. QED
        BY <3>1, <3>2
    <2>9. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF IndAuto

  <1>6. CASE \E i \in Node, v \in Value : Decide(i, v)
    <2>1. PICK i \in Node, v \in Value : Decide(i, v)
      BY <1>6
    <2>2. TypeOK'
      BY <2>1, Z3 DEF IndAuto, TypeOK, Decide
    <2>3. StrConj_0'
      BY <2>1, Z3 DEF IndAuto, StrConj_0, Decide
    <2>4. StrConj_1'
      BY <2>1, Z3 DEF IndAuto, StrConj_1, Decide
    <2>5. StrConj_2'
      <3> SUFFICES ASSUME NEW n \in Node,
                         NEW val \in Value,
                         <<n, val>> \in decided'
                   PROVE leader'[n]
        BY DEF StrConj_2
      <3>1. CASE <<n, val>> \in decided
        <4>1. leader[n]
          BY <3>1 DEF IndAuto, StrConj_2
        <4>2. QED
          BY <2>1, <4>1 DEF Decide
      <3>2. CASE <<n, val>> \notin decided
        <4>1. n = i /\ val = v
          BY <2>1, <3>2 DEF Decide, Z3
        <4>2. leader[i]
          BY <2>1 DEF Decide
        <4>3. leader'[i] = leader[i]
          BY <2>1, <4>2 DEF Decide
        <4>4. QED
          BY <4>1, <4>2, <4>3, Z3
      <3>3. QED
        BY <3>1, <3>2
    <2>6. StrConj_3'
      BY <2>1, Z3 DEF IndAuto, StrConj_3, Decide
    <2>7. StrConj_4'
      <3> SUFFICES ASSUME NEW n \in Node,
                         leader'[n]
                   PROVE \E Q \in Quorum : \A x \in Q : <<n, x>> \in votes'
        BY DEF StrConj_4
      <3>1. leader[n]
        BY <2>1, Z3 DEF Decide
      <3>2. PICK Q \in Quorum : \A x \in Q : <<n, x>> \in votes
        BY <3>1 DEF IndAuto, StrConj_4
      <3>3. votes' = votes
        BY <2>1 DEF Decide
      <3>4. \A x \in Q : <<n, x>> \in votes'
        BY <3>2, <3>3, Z3
      <3>5. QED
        BY <3>2, <3>4
    <2>8. Safety'
      <3> SUFFICES ASSUME NEW n1 \in Node,
                         NEW n2 \in Node,
                         NEW v1 \in Value,
                         NEW v2 \in Value,
                         <<n1, v1>> \in decided',
                         <<n2, v2>> \in decided'
                   PROVE v1 = v2
        BY DEF Safety
      <3>1. CASE <<n1, v1>> \in decided /\ <<n2, v2>> \in decided
        BY <3>1 DEF IndAuto, Safety
      <3>2. CASE <<n1, v1>> \in decided /\ <<n2, v2>> \notin decided
        <4>1. n2 = i /\ v2 = v
          BY <2>1, <3>2 DEF Decide, Z3
        <4>2. leader[n1]
          BY <3>2 DEF IndAuto, StrConj_2
        <4>3. n1 = i
          BY LeaderUnique, <2>1, <4>2 DEF IndAuto, Decide
        <4>4. FALSE
          BY <2>1, <3>2, <4>1, <4>3 DEF Decide, Z3
        <4>5. QED
          BY <4>4
      <3>3. CASE <<n2, v2>> \in decided /\ <<n1, v1>> \notin decided
        <4>1. n1 = i /\ v1 = v
          BY <2>1, <3>3 DEF Decide, Z3
        <4>2. leader[n2]
          BY <3>3 DEF IndAuto, StrConj_2
        <4>3. n2 = i
          BY LeaderUnique, <2>1, <4>2 DEF IndAuto, Decide
        <4>4. FALSE
          BY <2>1, <3>3, <4>1, <4>3 DEF Decide, Z3
        <4>5. QED
          BY <4>4
      <3>4. CASE <<n1, v1>> \notin decided /\ <<n2, v2>> \notin decided
        <4>1. n1 = i /\ v1 = v
          BY <2>1, <3>4 DEF Decide, Z3
        <4>2. n2 = i /\ v2 = v
          BY <2>1, <3>4 DEF Decide, Z3
        <4>3. QED
          BY <4>1, <4>2, Z3
      <3>5. QED
        BY <3>1, <3>2, <3>3, <3>4
    <2>9. QED
      BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF IndAuto

  <1>7. QED
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6
       DEF Next, SendRequestVoteAction, SendVoteAction, RecvVoteAction,
           ChooseVotingQuorumAction, BecomeLeaderAction, DecideAction

====
