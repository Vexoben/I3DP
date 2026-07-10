---- MODULE consensus_wo_decide_IndProofs ----
EXTENDS consensus_wo_decide, TLAPS

\* I3DP result source:
\* outputs/benchmarks/consensus_wo_decide.out
\* Proof uses TypeOK.

StrConj_0 ==
  \A i, j \in Node : votes[<<i, j>>] => voted[j]

StrConj_1 ==
  \A i, j \in Node : vote_msg[<<i, j>>] => voted[i]

StrConj_2 ==
  \A i, j \in Node : votes[<<i, j>>] => vote_msg[<<j, i>>]

StrConj_3 ==
  \A i \in Node : votes[<<i, i>>] => vote_request_msg[<<i, i>>]

StrConj_4 ==
  \A i, j \in Node : vote_msg[<<i, j>>] => vote_request_msg[<<j, i>>]

StrConj_5 ==
  \A i \in Node : leader[i] => \A v \in voting_quorum : votes[<<i, v>>]

StrConj_6 ==
  \A i, j1, j2 \in Node : votes[<<j1, i>>] /\ votes[<<j2, i>>] => j1 = j2

StrConj_7 ==
  \A i, j1, j2 \in Node : vote_msg[<<i, j1>>] /\ vote_msg[<<i, j2>>] => j1 = j2

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ StrConj_1
  /\ StrConj_2
  /\ StrConj_5
  /\ StrConj_7

AXIOM QuorumsAreNodePowersets == Quorums \subseteq SUBSET Node
AXIOM EmptyNotInQuorums == {} \notin Quorums
AXIOM QuorumsOverlap == \A Q1, Q2 \in Quorums : Q1 \cap Q2 # {}

LEMMA QuorumsInNode ==
ASSUME IndAuto
PROVE \A k \in voting_quorum : k \in Node
BY QuorumsAreNodePowersets DEF IndAuto, TypeOK

THEOREM Init => IndAuto
  BY DEF Init, IndAuto, TypeOK, Safety, StrConj_1, StrConj_2, StrConj_5,
    StrConj_7

THEOREM IndAuto /\ Next => IndAuto'
  <1> SUFFICES ASSUME IndAuto, Next
               PROVE IndAuto'
    OBVIOUS
  <1>1. TypeOK'
    <2>1. CASE \E i, j \in Node : SendRequestVote(i, j)
      BY <2>1 DEF IndAuto, TypeOK, SendRequestVote
    <2>2. CASE \E i, j \in Node : SendVote(i, j)
      BY <2>2 DEF IndAuto, TypeOK, SendVote
    <2>3. CASE \E i, j \in Node : RecvVote(i, j)
      BY <2>3 DEF IndAuto, TypeOK, RecvVote
    <2>4. CASE \E i \in Node : ChooseVotingQuorum(i)
      BY <2>4 DEF IndAuto, TypeOK, ChooseVotingQuorum
    <2>5. CASE \E i \in Node : BecomeLeader(i)
      BY <2>5 DEF IndAuto, TypeOK, BecomeLeader
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next

  <1>2. Safety'
    <2>1. CASE \E i, j \in Node : SendRequestVote(i, j)
      BY <2>1 DEF IndAuto, Safety, SendRequestVote
    <2>2. CASE \E i, j \in Node : SendVote(i, j)
      BY <2>2 DEF IndAuto, Safety, SendVote
    <2>3. CASE \E i, j \in Node : RecvVote(i, j)
      BY <2>3 DEF IndAuto, Safety, RecvVote
    <2>4. CASE \E i \in Node : ChooseVotingQuorum(i)
      BY <2>4 DEF IndAuto, Safety, ChooseVotingQuorum
    <2>5. CASE \E i \in Node : BecomeLeader(i)
      <3>1. PICK i \in Node : BecomeLeader(i)
        BY <2>5
      <3>2. i \in DOMAIN leader
        BY <3>1 DEF IndAuto, TypeOK
      <3>3. leader'[i] = TRUE
        BY <3>1, <3>2, Z3 DEF BecomeLeader
      <3>4. SUFFICES ASSUME NEW j \in Node,
                            leader'[j] = TRUE,
                            j # i
                    PROVE FALSE
        BY <3>3 DEF Safety
      <3>5. j \in DOMAIN leader
        BY <3>4 DEF IndAuto, TypeOK
      <3>6. leader'[j] = leader[j]
        BY <3>1, <3>4, <3>5, Z3 DEF BecomeLeader
      <3>7. leader[j] = TRUE
        BY <3>4, <3>6, Z3
      <3>8. PICK k \in Node : k \in voting_quorum
        BY <3>1, QuorumsInNode DEF BecomeLeader
      <3>9. votes[<<i, k>>]
        BY <3>1, <3>8 DEF BecomeLeader
      <3>10. votes[<<j, k>>]
        BY <3>7, <3>8 DEF IndAuto, StrConj_5
      <3>11. vote_msg[<<k, i>>]
        BY <3>9 DEF IndAuto, StrConj_2
      <3>12. vote_msg[<<k, j>>]
        BY <3>10 DEF IndAuto, StrConj_2
      <3>13. i = j
        BY <3>11, <3>12 DEF IndAuto, StrConj_7
      <3>14. QED
        BY <3>4, <3>13
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next

  <1>4. StrConj_1'
    <2>1. CASE \E i, j \in Node : SendRequestVote(i, j)
      BY <2>1 DEF IndAuto, StrConj_1, SendRequestVote
    <2>2. CASE \E i, j \in Node : SendVote(i, j)
      <3>1. PICK src, dst \in Node : SendVote(src, dst)
        BY <2>2
      <3>2. SUFFICES ASSUME NEW i \in Node,
                            NEW j \in Node,
                            vote_msg'[<<i, j>>]
                    PROVE voted'[i]
        BY DEF StrConj_1
      <3>3. CASE <<i, j>> = <<src, dst>>
        <4>1. i = src
          BY <3>3
        <4>2. src \in DOMAIN voted
          BY <3>1 DEF IndAuto, TypeOK
        <4>3. voted'[src] = TRUE
          BY <3>1, <4>2, Z3 DEF SendVote
        <4>4. QED
          BY <4>1, <4>3
      <3>4. CASE <<i, j>> # <<src, dst>>
        <4>1. <<i, j>> \in DOMAIN vote_msg
          BY <3>2 DEF IndAuto, TypeOK
        <4>2. vote_msg'[<<i, j>>] = vote_msg[<<i, j>>]
          BY <3>1, <3>4, <4>1, Z3 DEF SendVote
        <4>3. vote_msg[<<i, j>>]
          BY <3>2, <4>2, Z3
        <4>4. voted[i]
          BY <4>3 DEF IndAuto, StrConj_1
        <4>5. CASE i = src
          <5>1. src \in DOMAIN voted
            BY <3>1 DEF IndAuto, TypeOK
          <5>2. voted'[src] = TRUE
            BY <3>1, <5>1, Z3 DEF SendVote
          <5>3. QED
            BY <4>5, <5>2
        <4>6. CASE i # src
          <5>1. i \in DOMAIN voted
            BY <3>2 DEF IndAuto, TypeOK
          <5>2. voted'[i] = voted[i]
            BY <3>1, <4>6, <5>1, Z3 DEF SendVote
          <5>3. QED
            BY <4>4, <5>2
        <4>7. QED
          BY <4>5, <4>6
      <3>5. QED
        BY <3>3, <3>4
    <2>3. CASE \E i, j \in Node : RecvVote(i, j)
      BY <2>3 DEF IndAuto, StrConj_1, RecvVote
    <2>4. CASE \E i \in Node : ChooseVotingQuorum(i)
      BY <2>4 DEF IndAuto, StrConj_1, ChooseVotingQuorum
    <2>5. CASE \E i \in Node : BecomeLeader(i)
      BY <2>5 DEF IndAuto, StrConj_1, BecomeLeader
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next

  <1>5. StrConj_2'
    <2>1. CASE \E i, j \in Node : SendRequestVote(i, j)
      BY <2>1 DEF IndAuto, StrConj_2, SendRequestVote
    <2>2. CASE \E i, j \in Node : SendVote(i, j)
      <3>1. PICK src, dst \in Node : SendVote(src, dst)
        BY <2>2
      <3>2. SUFFICES ASSUME NEW cand \in Node,
                            NEW voter \in Node,
                            votes'[<<cand, voter>>]
                    PROVE vote_msg'[<<voter, cand>>]
        BY DEF StrConj_2
      <3>3. votes' = votes
        BY <3>1 DEF SendVote
      <3>4. votes[<<cand, voter>>]
        BY <3>2, <3>3
      <3>5. vote_msg[<<voter, cand>>]
        BY <3>4 DEF IndAuto, StrConj_2
      <3>6. CASE <<voter, cand>> = <<src, dst>>
        <4>1. <<src, dst>> \in DOMAIN vote_msg
          BY <3>1 DEF IndAuto, TypeOK
        <4>2. vote_msg'[<<src, dst>>] = TRUE
          BY <3>1, <4>1, Z3 DEF SendVote
        <4>3. QED
          BY <3>6, <4>2
      <3>7. CASE <<voter, cand>> # <<src, dst>>
        <4>1. <<voter, cand>> \in DOMAIN vote_msg
          BY <3>2 DEF IndAuto, TypeOK
        <4>2. vote_msg'[<<voter, cand>>] = vote_msg[<<voter, cand>>]
          BY <3>1, <3>7, <4>1, Z3 DEF SendVote
        <4>3. QED
          BY <3>5, <4>2
      <3>8. QED
        BY <3>6, <3>7
    <2>3. CASE \E i, j \in Node : RecvVote(i, j)
      <3>1. PICK i, sender \in Node : RecvVote(i, sender)
        BY <2>3
      <3>2. SUFFICES ASSUME NEW cand \in Node,
                            NEW voter \in Node,
                            votes'[<<cand, voter>>]
                    PROVE vote_msg'[<<voter, cand>>]
        BY DEF StrConj_2
      <3>3. CASE <<cand, voter>> = <<i, sender>>
        BY <3>1, <3>3 DEF RecvVote
      <3>4. CASE <<cand, voter>> # <<i, sender>>
        <4>1. <<cand, voter>> \in DOMAIN votes
          BY <3>2 DEF IndAuto, TypeOK
        <4>2. votes'[<<cand, voter>>] = votes[<<cand, voter>>]
          BY <3>1, <3>4, <4>1, Z3 DEF RecvVote
        <4>3. votes[<<cand, voter>>]
          BY <3>2, <4>2, Z3
        <4>4. vote_msg[<<voter, cand>>]
          BY <4>3 DEF IndAuto, StrConj_2
        <4>5. vote_msg' = vote_msg
          BY <3>1 DEF RecvVote
        <4>6. QED
          BY <4>4, <4>5
      <3>5. QED
        BY <3>3, <3>4
    <2>4. CASE \E i \in Node : ChooseVotingQuorum(i)
      BY <2>4 DEF IndAuto, StrConj_2, ChooseVotingQuorum
    <2>5. CASE \E i \in Node : BecomeLeader(i)
      BY <2>5 DEF IndAuto, StrConj_2, BecomeLeader
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next

  <1>8. StrConj_5'
    <2>1. CASE \E i, j \in Node : SendRequestVote(i, j)
      BY <2>1 DEF IndAuto, StrConj_5, SendRequestVote
    <2>2. CASE \E i, j \in Node : SendVote(i, j)
      BY <2>2 DEF IndAuto, StrConj_5, SendVote
    <2>3. CASE \E i, j \in Node : RecvVote(i, j)
      <3>1. PICK cand, sender \in Node : RecvVote(cand, sender)
        BY <2>3
      <3>2. SUFFICES ASSUME NEW i \in Node,
                            NEW v \in voting_quorum',
                            leader'[i]
                    PROVE votes'[<<i, v>>]
        BY DEF StrConj_5
      <3>3. leader' = leader
        BY <3>1 DEF RecvVote
      <3>4. voting_quorum' = voting_quorum
        BY <3>1 DEF RecvVote
      <3>5. leader[i]
        BY <3>2, <3>3
      <3>6. v \in voting_quorum
        BY <3>2, <3>4
      <3>7. votes[<<i, v>>]
        BY <3>5, <3>6 DEF IndAuto, StrConj_5
      <3>8. CASE <<i, v>> = <<cand, sender>>
        <4>1. <<cand, sender>> \in DOMAIN votes
          BY <3>1 DEF IndAuto, TypeOK
        <4>2. votes'[<<cand, sender>>] = TRUE
          BY <3>1, <4>1, Z3 DEF RecvVote
        <4>3. QED
          BY <3>8, <4>2
      <3>9. CASE <<i, v>> # <<cand, sender>>
        <4>1. v \in Node
          BY <3>6, QuorumsInNode DEF IndAuto, TypeOK
        <4>2. <<i, v>> \in DOMAIN votes
          BY <3>2, <4>1 DEF IndAuto, TypeOK
        <4>3. votes'[<<i, v>>] = votes[<<i, v>>]
          BY <3>1, <3>9, <4>2, Z3 DEF RecvVote
        <4>4. QED
          BY <3>7, <4>3
      <3>10. QED
        BY <3>8, <3>9
    <2>4. CASE \E who \in Node : ChooseVotingQuorum(who)
      <3>1. PICK who \in Node : ChooseVotingQuorum(who)
        BY <2>4
      <3>2. PICK Q \in Quorums : \A v \in Q : votes[<<who, v>>] /\ voting_quorum' = Q
        BY <3>1 DEF ChooseVotingQuorum
      <3>3. SUFFICES ASSUME NEW i \in Node,
                            NEW v \in voting_quorum',
                            leader'[i]
                    PROVE votes'[<<i, v>>]
        BY DEF StrConj_5
      <3>4. leader' = leader
        BY <3>1 DEF ChooseVotingQuorum
      <3>5. leader[i]
        BY <3>3, <3>4
      <3>6. PICK oldv \in Node : oldv \in voting_quorum
        BY QuorumsInNode, EmptyNotInQuorums DEF IndAuto, TypeOK
      <3>7. PICK meet \in Node : meet \in voting_quorum /\ meet \in Q
        BY <3>2, <3>6, QuorumsOverlap, QuorumsInNode DEF IndAuto, TypeOK
      <3>8. votes[<<i, meet>>]
        BY <3>5, <3>7 DEF IndAuto, StrConj_5
      <3>9. votes[<<who, meet>>]
        BY <3>2, <3>7
      <3>10. vote_msg[<<meet, i>>]
        BY <3>8 DEF IndAuto, StrConj_2
      <3>11. vote_msg[<<meet, who>>]
        BY <3>9 DEF IndAuto, StrConj_2
      <3>12. i = who
        BY <3>10, <3>11 DEF IndAuto, StrConj_7
      <3>13. Q # {}
        BY <3>2, EmptyNotInQuorums
      <3>14. PICK w : w \in Q
        BY <3>13
      <3>15. w \in Node
        BY <3>2, <3>14, QuorumsAreNodePowersets
      <3>16. voting_quorum' = Q
        BY <3>2, <3>14
      <3>17. v \in Q
        BY <3>3, <3>16
      <3>18. votes[<<i, v>>]
        BY <3>2, <3>12, <3>17
      <3>19. votes' = votes
        BY <3>1 DEF ChooseVotingQuorum
      <3>20. QED
        BY <3>18, <3>19
    <2>5. CASE \E i \in Node : BecomeLeader(i)
      <3>1. PICK who \in Node : BecomeLeader(who)
        BY <2>5
      <3>2. SUFFICES ASSUME NEW i \in Node,
                            NEW v \in voting_quorum',
                            leader'[i]
                    PROVE votes'[<<i, v>>]
        BY DEF StrConj_5
      <3>3. voting_quorum' = voting_quorum
        BY <3>1 DEF BecomeLeader
      <3>4. votes' = votes
        BY <3>1 DEF BecomeLeader
      <3>5. CASE i = who
        <4>1. v \in voting_quorum
          BY <3>2, <3>3
        <4>2. votes[<<who, v>>]
          BY <3>1, <4>1 DEF BecomeLeader
        <4>3. QED
          BY <3>4, <3>5, <4>2
      <3>6. CASE i # who
        <4>1. i \in DOMAIN leader
          BY <3>2 DEF IndAuto, TypeOK
        <4>2. leader'[i] = leader[i]
          BY <3>1, <3>6, <4>1, Z3 DEF BecomeLeader
        <4>3. leader[i]
          BY <3>2, <4>2, Z3
        <4>4. v \in voting_quorum
          BY <3>2, <3>3
        <4>5. votes[<<i, v>>]
          BY <4>3, <4>4 DEF IndAuto, StrConj_5
        <4>6. QED
          BY <3>4, <4>5
      <3>7. QED
        BY <3>5, <3>6
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next

  <1>10. StrConj_7'
    <2>1. CASE \E i, j \in Node : SendRequestVote(i, j)
      BY <2>1 DEF IndAuto, StrConj_7, SendRequestVote
    <2>2. CASE \E src, dst \in Node : SendVote(src, dst)
      <3>1. PICK src, dst \in Node : SendVote(src, dst)
        BY <2>2
      <3>2. SUFFICES ASSUME NEW i \in Node,
                            NEW j1 \in Node,
                            NEW j2 \in Node,
                            vote_msg'[<<i, j1>>],
                            vote_msg'[<<i, j2>>]
                    PROVE j1 = j2
        BY DEF StrConj_7
      <3>3. CASE i # src
        <4>1. <<i, j1>> \in DOMAIN vote_msg
          BY <3>2 DEF IndAuto, TypeOK
        <4>2. <<i, j2>> \in DOMAIN vote_msg
          BY <3>2 DEF IndAuto, TypeOK
        <4>3. vote_msg'[<<i, j1>>] = vote_msg[<<i, j1>>]
          BY <3>1, <3>3, <4>1, Z3 DEF SendVote
        <4>4. vote_msg'[<<i, j2>>] = vote_msg[<<i, j2>>]
          BY <3>1, <3>3, <4>2, Z3 DEF SendVote
        <4>5. vote_msg[<<i, j1>>]
          BY <3>2, <4>3, Z3
        <4>6. vote_msg[<<i, j2>>]
          BY <3>2, <4>4, Z3
        <4>7. QED
          BY <4>5, <4>6 DEF IndAuto, StrConj_7
      <3>4. CASE i = src
        <4>1. CASE j1 = dst /\ j2 = dst
          BY <4>1
        <4>2. CASE j1 # dst
          <5>1. <<src, j1>> \in DOMAIN vote_msg
            BY <3>2 DEF IndAuto, TypeOK
          <5>2. vote_msg'[<<src, j1>>] = vote_msg[<<src, j1>>]
            BY <3>1, <3>4, <4>2, <5>1, Z3 DEF SendVote
          <5>3. vote_msg'[<<src, j1>>]
            BY <3>2, <3>4
          <5>4. vote_msg[<<src, j1>>]
            BY <5>2, <5>3
          <5>5. voted[src]
            BY <5>4 DEF IndAuto, StrConj_1
          <5>6. ~voted[src]
            BY <3>1 DEF SendVote
          <5>7. FALSE
            BY <5>5, <5>6
          <5>8. QED
            BY <5>7
        <4>3. CASE j1 = dst /\ j2 # dst
          <5>1. <<src, j2>> \in DOMAIN vote_msg
            BY <3>2 DEF IndAuto, TypeOK
          <5>2. vote_msg'[<<src, j2>>] = vote_msg[<<src, j2>>]
            BY <3>1, <3>4, <4>3, <5>1, Z3 DEF SendVote
          <5>3. vote_msg'[<<src, j2>>]
            BY <3>2, <3>4
          <5>4. vote_msg[<<src, j2>>]
            BY <5>2, <5>3
          <5>5. voted[src]
            BY <5>4 DEF IndAuto, StrConj_1
          <5>6. ~voted[src]
            BY <3>1 DEF SendVote
          <5>7. FALSE
            BY <5>5, <5>6
          <5>8. QED
            BY <5>7
        <4>4. QED
          BY <4>1, <4>2, <4>3
      <3>5. QED
        BY <3>3, <3>4
    <2>3. CASE \E i, j \in Node : RecvVote(i, j)
      BY <2>3 DEF IndAuto, StrConj_7, RecvVote
    <2>4. CASE \E i \in Node : ChooseVotingQuorum(i)
      BY <2>4 DEF IndAuto, StrConj_7, ChooseVotingQuorum
    <2>5. CASE \E i \in Node : BecomeLeader(i)
      BY <2>5 DEF IndAuto, StrConj_7, BecomeLeader
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next

  <1>11. QED
    BY <1>1, <1>2, <1>4, <1>5, <1>8, <1>10 DEF IndAuto
====
