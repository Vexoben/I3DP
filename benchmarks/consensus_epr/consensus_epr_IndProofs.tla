---- MODULE consensus_epr_IndProofs ----
EXTENDS consensus_epr, FiniteSetTheorems, TLAPS

\* I3DP result source:
\* outputs/benchmarks/consensus_epr.out
\* Proof uses TypeOK.

StrConj_0 ==
  \A i \in Node : i \in votes[i] => voted[i]

StrConj_1 ==
  \A i \in Node : decided[i] # {} => leader[i]

StrConj_2 ==
  \A i, j \in Node : j \in votes[i] => voted[j]

StrConj_3 ==
  \A i, j \in Node : <<i, j>> \in vote_msg => voted[i]

StrConj_4 ==
  \A i, j \in Node : (leader[i] /\ leader[j]) => i = j

StrConj_5 ==
  \A i, j \in Node : j \in votes[i] => <<j, i>> \in vote_msg

StrConj_6 ==
  \A i \in Node : leader[i] => \E Q \in Quorum : Q \subseteq votes[i]

StrConj_7 ==
  \A i, j1, j2 \in Node : (<<i,j1>> \in vote_msg /\ <<i,j2>> \in vote_msg) => j1 = j2

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ StrConj_1
  /\ StrConj_3
  /\ StrConj_5
  /\ StrConj_6
  /\ StrConj_7

AXIOM QuorumsAreNodePowersets == Quorum \subseteq SUBSET Node
AXIOM EmptyNotInQuorums == {} \notin Quorum
AXIOM QuorumsOverlap == \A Q1, Q2 \in Quorum : Q1 \cap Q2 # {}

LEMMA QuorumsInNode ==
  \A Q \in Quorum : Q \subseteq Node
  BY QuorumsAreNodePowersets

THEOREM Init => IndAuto
  BY DEF Init, IndAuto, TypeOK, Safety, StrConj_1, StrConj_3, StrConj_5, StrConj_6, StrConj_7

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
    <2>4. CASE \E i \in Node, Q \in Quorum : BecomeLeader(i, Q)
      BY <2>4 DEF IndAuto, TypeOK, BecomeLeader
    <2>5. CASE \E i, j \in Node, v \in Value : Decide(i, v)
      BY <2>5 DEF IndAuto, TypeOK, Decide
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next

  <1>2. Safety'
    <2>1. CASE \E i, j \in Node : SendRequestVote(i, j)
      BY <2>1 DEF IndAuto, Safety, SendRequestVote
    <2>2. CASE \E i, j \in Node : SendVote(i, j)
      BY <2>2 DEF IndAuto, Safety, SendVote
    <2>3. CASE \E i, j \in Node : RecvVote(i, j)
      BY <2>3 DEF IndAuto, Safety, RecvVote
    <2>4. CASE \E i \in Node, Q \in Quorum : BecomeLeader(i, Q)
      BY <2>4 DEF IndAuto, Safety, BecomeLeader
    <2>5. CASE \E i, j \in Node, v \in Value : Decide(i, v)
      <3>1. PICK who, dummy \in Node, val \in Value : Decide(who, val)
        BY <2>5
      <3>2. SUFFICES ASSUME NEW n1 \in Node,
                            NEW n2 \in Node,
                            NEW v1 \in Value,
                            NEW v2 \in Value,
                            v1 \in decided'[n1],
                            v2 \in decided'[n2]
                    PROVE v1 = v2
        BY DEF Safety
      <3>3. CASE n1 # who /\ n2 # who
        <4>1. n1 \in DOMAIN decided
          BY <3>2 DEF IndAuto, TypeOK
        <4>2. n2 \in DOMAIN decided
          BY <3>2 DEF IndAuto, TypeOK
        <4>3. decided'[n1] = decided[n1]
          BY <3>1, <3>3, <4>1, Z3 DEF Decide
        <4>4. decided'[n2] = decided[n2]
          BY <3>1, <3>3, <4>2, Z3 DEF Decide
        <4>5. v1 \in decided[n1]
          BY <3>2, <4>3
        <4>6. v2 \in decided[n2]
          BY <3>2, <4>4
        <4>7. QED
          BY <4>5, <4>6 DEF IndAuto, Safety
      <3>4. CASE n1 = who /\ n2 = who
        <4>1. who \in DOMAIN decided
          BY <3>1 DEF IndAuto, TypeOK
        <4>2. decided'[who] = decided[who] \cup {val}
          BY <3>1, <4>1, Z3 DEF Decide
        <4>3. v1 = val
          BY <3>1, <3>2, <3>4, <4>2 DEF Decide
        <4>4. v2 = val
          BY <3>1, <3>2, <3>4, <4>2 DEF Decide
        <4>5. QED
          BY <4>3, <4>4
      <3>5. CASE n1 = who /\ n2 # who
        <4>1. who \in DOMAIN decided
          BY <3>1 DEF IndAuto, TypeOK
        <4>2. decided'[who] = decided[who] \cup {val}
          BY <3>1, <4>1, Z3 DEF Decide
        <4>3. v1 = val
          BY <3>1, <3>2, <3>5, <4>2 DEF Decide
        <4>4. n2 \in DOMAIN decided
          BY <3>2 DEF IndAuto, TypeOK
        <4>5. decided'[n2] = decided[n2]
          BY <3>1, <3>5, <4>4, Z3 DEF Decide
        <4>6. v2 \in decided[n2]
          BY <3>2, <4>5
        <4>7. leader[n2]
          BY <4>6 DEF IndAuto, StrConj_1
        <4>8. PICK Q2 \in Quorum : Q2 \subseteq votes[n2]
          BY <4>7 DEF IndAuto, StrConj_6
        <4>9. leader[who]
          BY <3>1 DEF Decide
        <4>10. PICK Q \in Quorum : Q \subseteq votes[who]
          BY <4>9 DEF IndAuto, StrConj_6
        <4>11. PICK x \in Node : x \in Q /\ x \in Q2
          BY <4>8, <4>10, QuorumsOverlap, QuorumsInNode
        <4>12. x \in votes[who]
          BY <4>10, <4>11
        <4>13. x \in votes[n2]
          BY <4>8, <4>11
        <4>14. <<x, who>> \in vote_msg
          BY <4>12 DEF IndAuto, StrConj_5
        <4>15. <<x, n2>> \in vote_msg
          BY <4>13 DEF IndAuto, StrConj_5
        <4>16. who = n2
          BY <4>14, <4>15 DEF IndAuto, StrConj_7
        <4>17. decided[who] = {}
          BY <3>1 DEF Decide
        <4>18. FALSE
          BY <3>5, <4>6, <4>16, <4>17
        <4>19. QED
          BY <4>18
      <3>6. CASE n1 # who /\ n2 = who
        <4>1. who \in DOMAIN decided
          BY <3>1 DEF IndAuto, TypeOK
        <4>2. decided'[who] = decided[who] \cup {val}
          BY <3>1, <4>1, Z3 DEF Decide
        <4>3. v2 = val
          BY <3>1, <3>2, <3>6, <4>2 DEF Decide
        <4>4. n1 \in DOMAIN decided
          BY <3>2 DEF IndAuto, TypeOK
        <4>5. decided'[n1] = decided[n1]
          BY <3>1, <3>6, <4>4, Z3 DEF Decide
        <4>6. v1 \in decided[n1]
          BY <3>2, <4>5
        <4>7. leader[n1]
          BY <4>6 DEF IndAuto, StrConj_1
        <4>8. PICK Q1 \in Quorum : Q1 \subseteq votes[n1]
          BY <4>7 DEF IndAuto, StrConj_6
        <4>9. leader[who]
          BY <3>1 DEF Decide
        <4>10. PICK Q \in Quorum : Q \subseteq votes[who]
          BY <4>9 DEF IndAuto, StrConj_6
        <4>11. PICK x \in Node : x \in Q1 /\ x \in Q
          BY <4>8, <4>10, QuorumsOverlap, QuorumsInNode
        <4>12. x \in votes[n1]
          BY <4>8, <4>11
        <4>13. x \in votes[who]
          BY <4>10, <4>11
        <4>14. <<x, n1>> \in vote_msg
          BY <4>12 DEF IndAuto, StrConj_5
        <4>15. <<x, who>> \in vote_msg
          BY <4>13 DEF IndAuto, StrConj_5
        <4>16. n1 = who
          BY <4>14, <4>15 DEF IndAuto, StrConj_7
        <4>17. decided[who] = {}
          BY <3>1 DEF Decide
        <4>18. FALSE
          BY <3>6, <4>6, <4>16, <4>17
        <4>19. QED
          BY <4>18
      <3>7. QED
        BY <3>3, <3>4, <3>5, <3>6
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next

  <1>4. StrConj_1'
    <2>1. CASE \E i, j \in Node : SendRequestVote(i, j)
      BY <2>1 DEF IndAuto, StrConj_1, SendRequestVote
    <2>2. CASE \E i, j \in Node : SendVote(i, j)
      BY <2>2 DEF IndAuto, StrConj_1, SendVote
    <2>3. CASE \E i, j \in Node : RecvVote(i, j)
      BY <2>3 DEF IndAuto, StrConj_1, RecvVote
    <2>4. CASE \E i \in Node, Q \in Quorum : BecomeLeader(i, Q)
      <3>1. PICK who \in Node, Q \in Quorum : BecomeLeader(who, Q)
        BY <2>4
      <3>2. SUFFICES ASSUME NEW i \in Node,
                            decided'[i] # {}
                    PROVE leader'[i]
        BY DEF StrConj_1
      <3>3. decided' = decided
        BY <3>1 DEF BecomeLeader
      <3>4. decided[i] # {}
        BY <3>2, <3>3
      <3>5. leader[i]
        BY <3>4 DEF IndAuto, StrConj_1
      <3>6. CASE i = who
        <4>1. who \in DOMAIN leader
          BY <3>1 DEF IndAuto, TypeOK
        <4>2. leader'[who] = TRUE
          BY <3>1, <4>1, Z3 DEF BecomeLeader
        <4>3. QED
          BY <3>6, <4>2
      <3>7. CASE i # who
        <4>1. i \in DOMAIN leader
          BY <3>2 DEF IndAuto, TypeOK
        <4>2. leader'[i] = leader[i]
          BY <3>1, <3>7, <4>1, Z3 DEF BecomeLeader
        <4>3. QED
          BY <3>5, <4>2
      <3>8. QED
        BY <3>6, <3>7
    <2>5. CASE \E i, j \in Node, v \in Value : Decide(i, v)
      <3>1. PICK who, dummy \in Node, val \in Value : Decide(who, val)
        BY <2>5
      <3>2. SUFFICES ASSUME NEW i \in Node,
                            decided'[i] # {}
                    PROVE leader'[i]
        BY DEF StrConj_1
      <3>3. CASE i = who
        <4>1. leader[who]
          BY <3>1 DEF Decide
        <4>2. leader' = leader
          BY <3>1 DEF Decide
        <4>3. QED
          BY <3>3, <4>1, <4>2
      <3>4. CASE i # who
        <4>1. i \in DOMAIN decided
          BY <3>2 DEF IndAuto, TypeOK
        <4>2. decided'[i] = decided[i]
          BY <3>1, <3>4, <4>1, Z3 DEF Decide
        <4>3. decided[i] # {}
          BY <3>2, <4>2
        <4>4. leader[i]
          BY <4>3 DEF IndAuto, StrConj_1
        <4>5. leader' = leader
          BY <3>1 DEF Decide
        <4>6. QED
          BY <4>4, <4>5
      <3>5. QED
        BY <3>3, <3>4
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next

  <1>6. StrConj_3'
    <2>1. CASE \E i, j \in Node : SendRequestVote(i, j)
      BY <2>1 DEF IndAuto, StrConj_3, SendRequestVote
    <2>2. CASE \E src, dst \in Node : SendVote(src, dst)
      <3>1. PICK src, dst \in Node : SendVote(src, dst)
        BY <2>2
      <3>2. SUFFICES ASSUME NEW i \in Node,
                            NEW j \in Node,
                            <<i, j>> \in vote_msg'
                    PROVE voted'[i]
        BY DEF StrConj_3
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
        <4>1. <<i, j>> \in vote_msg
          BY <3>1, <3>2, <3>4 DEF SendVote
        <4>2. voted[i]
          BY <4>1 DEF IndAuto, StrConj_3
        <4>3. CASE i = src
          <5>1. src \in DOMAIN voted
            BY <3>1 DEF IndAuto, TypeOK
          <5>2. voted'[src] = TRUE
            BY <3>1, <5>1, Z3 DEF SendVote
          <5>3. QED
            BY <4>3, <5>2
        <4>4. CASE i # src
          <5>1. i \in DOMAIN voted
            BY <3>2 DEF IndAuto, TypeOK
          <5>2. voted'[i] = voted[i]
            BY <3>1, <4>4, <5>1, Z3 DEF SendVote
          <5>3. QED
            BY <4>2, <5>2
        <4>5. QED
          BY <4>3, <4>4
      <3>5. QED
        BY <3>3, <3>4
    <2>3. CASE \E i, j \in Node : RecvVote(i, j)
      BY <2>3 DEF IndAuto, StrConj_3, RecvVote
    <2>4. CASE \E i \in Node, Q \in Quorum : BecomeLeader(i, Q)
      BY <2>4 DEF IndAuto, StrConj_3, BecomeLeader
    <2>5. CASE \E i, j \in Node, v \in Value : Decide(i, v)
      BY <2>5 DEF IndAuto, StrConj_3, Decide
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next

  <1>8. StrConj_5'
    <2>1. CASE \E i, j \in Node : SendRequestVote(i, j)
      BY <2>1 DEF IndAuto, StrConj_5, SendRequestVote
    <2>2. CASE \E i, j \in Node : SendVote(i, j)
      BY <2>2 DEF IndAuto, StrConj_5, SendVote
    <2>3. CASE \E n, sender \in Node : RecvVote(n, sender)
      <3>1. PICK n, sender \in Node : RecvVote(n, sender)
        BY <2>3
      <3>2. SUFFICES ASSUME NEW i \in Node,
                            NEW j \in Node,
                            j \in votes'[i]
                    PROVE <<j, i>> \in vote_msg'
        BY DEF StrConj_5
      <3>3. CASE i # n
        <4>1. i \in DOMAIN votes
          BY <3>2 DEF IndAuto, TypeOK
        <4>2. votes'[i] = votes[i]
          BY <3>1, <3>3, <4>1, Z3 DEF RecvVote
        <4>3. j \in votes[i]
          BY <3>2, <4>2
        <4>4. <<j, i>> \in vote_msg
          BY <4>3 DEF IndAuto, StrConj_5
        <4>5. vote_msg' = vote_msg
          BY <3>1 DEF RecvVote
        <4>6. QED
          BY <4>4, <4>5
      <3>4. CASE i = n
        <4>1. CASE j \in votes[n]
          <5>1. <<j, n>> \in vote_msg
            BY <4>1 DEF IndAuto, StrConj_5
          <5>2. vote_msg' = vote_msg
            BY <3>1 DEF RecvVote
          <5>3. QED
            BY <3>4, <5>1, <5>2
        <4>2. CASE j \notin votes[n]
          <5>1. n \in DOMAIN votes
            BY <3>1 DEF IndAuto, TypeOK
          <5>2. votes'[n] = votes[n] \cup {sender}
            BY <3>1, <5>1, Z3 DEF RecvVote
          <5>3. j \in votes[n] \cup {sender}
            BY <3>2, <3>4, <5>2
          <5>4. j = sender
            BY <4>2, <5>3
          <5>5. <<sender, n>> \in vote_msg
            BY <3>1 DEF RecvVote
          <5>6. vote_msg' = vote_msg
            BY <3>1 DEF RecvVote
          <5>7. QED
            BY <3>4, <5>4, <5>5, <5>6
        <4>3. QED
          BY <4>1, <4>2
      <3>5. QED
        BY <3>3, <3>4
    <2>4. CASE \E i \in Node, Q \in Quorum : BecomeLeader(i, Q)
      BY <2>4 DEF IndAuto, StrConj_5, BecomeLeader
    <2>5. CASE \E i, j \in Node, v \in Value : Decide(i, v)
      BY <2>5 DEF IndAuto, StrConj_5, Decide
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next

  <1>9. StrConj_6'
    <2>1. CASE \E i, j \in Node : SendRequestVote(i, j)
      BY <2>1 DEF IndAuto, StrConj_6, SendRequestVote
    <2>2. CASE \E i, j \in Node : SendVote(i, j)
      BY <2>2 DEF IndAuto, StrConj_6, SendVote
    <2>3. CASE \E n, sender \in Node : RecvVote(n, sender)
      <3>1. PICK n, sender \in Node : RecvVote(n, sender)
        BY <2>3
      <3>2. SUFFICES ASSUME NEW i \in Node,
                            leader'[i]
                    PROVE \E Q \in Quorum : Q \subseteq votes'[i]
        BY DEF StrConj_6
      <3>3. leader' = leader
        BY <3>1 DEF RecvVote
      <3>4. leader[i]
        BY <3>2, <3>3
      <3>5. PICK Q \in Quorum : Q \subseteq votes[i]
        BY <3>4 DEF IndAuto, StrConj_6
      <3>6. CASE i = n
        <4>1. n \in DOMAIN votes
          BY <3>1 DEF IndAuto, TypeOK
        <4>2. votes'[n] = votes[n] \cup {sender}
          BY <3>1, <4>1, Z3 DEF RecvVote
        <4>3. Q \subseteq votes[n] \cup {sender}
          <5> SUFFICES ASSUME NEW x \in Q
                       PROVE x \in votes[n] \cup {sender}
            OBVIOUS
          <5>1. x \in votes[i]
            BY <3>5
          <5>2. x \in votes[n]
            BY <3>6, <5>1
          <5>3. QED
            BY <5>2
        <4>4. QED
          BY <3>6, <3>5, <4>3, <4>2
      <3>7. CASE i # n
        <4>1. i \in DOMAIN votes
          BY <3>2 DEF IndAuto, TypeOK
        <4>2. votes'[i] = votes[i]
          BY <3>1, <3>7, <4>1, Z3 DEF RecvVote
        <4>3. Q \subseteq votes'[i]
          BY <3>5, <4>2
        <4>4. QED
          BY <3>5, <4>3
      <3>8. QED
        BY <3>6, <3>7
    <2>4. CASE \E n \in Node, Q \in Quorum : BecomeLeader(n, Q)
      <3>1. PICK n \in Node, Q \in Quorum : BecomeLeader(n, Q)
        BY <2>4
      <3>2. SUFFICES ASSUME NEW i \in Node,
                            leader'[i]
                    PROVE \E Q0 \in Quorum : Q0 \subseteq votes'[i]
        BY DEF StrConj_6
      <3>3. CASE i = n
        <4>1. votes' = votes
          BY <3>1 DEF BecomeLeader
        <4>2. Q \subseteq votes[n]
          BY <3>1 DEF BecomeLeader
        <4>3. QED
          BY <3>1, <3>3, <4>1, <4>2
      <3>4. CASE i # n
        <4>1. i \in DOMAIN leader
          BY <3>2 DEF IndAuto, TypeOK
        <4>2. leader'[i] = leader[i]
          BY <3>1, <3>4, <4>1, Z3 DEF BecomeLeader
        <4>3. leader[i]
          BY <3>2, <4>2, Z3
        <4>4. PICK Q0 \in Quorum : Q0 \subseteq votes[i]
          BY <4>3 DEF IndAuto, StrConj_6
        <4>5. votes' = votes
          BY <3>1 DEF BecomeLeader
        <4>6. QED
          BY <4>4, <4>5
      <3>5. QED
        BY <3>3, <3>4
    <2>5. CASE \E i, j \in Node, v \in Value : Decide(i, v)
      BY <2>5 DEF IndAuto, StrConj_6, Decide
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next

  <1>10. StrConj_7'
    <2>1. CASE \E i, j \in Node : SendRequestVote(i, j)
      BY <2>1 DEF IndAuto, StrConj_7, SendRequestVote
    <2>2. CASE \E src, dst \in Node : SendVote(src, dst)
      <3>1. PICK src, dst \in Node : SendVote(src, dst)
        BY <2>2
      <3>2. SUFFICES ASSUME NEW i \in Node,
                            NEW j \in Node,
                            <<i, j>> \in vote_msg',
                            NEW k \in Node,
                            <<i, k>> \in vote_msg'
                    PROVE j = k
        BY DEF StrConj_7
      <3>3. CASE i # src
        <4>1. <<i, j>> \in vote_msg
          BY <3>1, <3>2, <3>3 DEF SendVote
        <4>2. <<i, k>> \in vote_msg
          BY <3>1, <3>2, <3>3 DEF SendVote
        <4>3. QED
          BY <4>1, <4>2 DEF IndAuto, StrConj_7
      <3>4. CASE i = src
        <4>1. CASE j = dst /\ k = dst
          BY <4>1
        <4>2. CASE j # dst
          <5>1. <<src, j>> \in vote_msg
            BY <3>1, <3>2, <3>4, <4>2 DEF SendVote
          <5>2. voted[src]
            BY <5>1 DEF IndAuto, StrConj_3
          <5>3. ~voted[src]
            BY <3>1 DEF SendVote
          <5>4. FALSE
            BY <5>2, <5>3
          <5>5. QED
            BY <5>4
        <4>3. CASE j = dst /\ k # dst
          <5>1. <<src, k>> \in vote_msg
            BY <3>1, <3>2, <3>4, <4>3 DEF SendVote
          <5>2. voted[src]
            BY <5>1 DEF IndAuto, StrConj_3
          <5>3. ~voted[src]
            BY <3>1 DEF SendVote
          <5>4. FALSE
            BY <5>2, <5>3
          <5>5. QED
            BY <5>4
        <4>4. QED
          BY <4>1, <4>2, <4>3
      <3>5. QED
        BY <3>3, <3>4
    <2>3. CASE \E i, j \in Node : RecvVote(i, j)
      BY <2>3 DEF IndAuto, StrConj_7, RecvVote
    <2>4. CASE \E i \in Node, Q \in Quorum : BecomeLeader(i, Q)
      BY <2>4 DEF IndAuto, StrConj_7, BecomeLeader
    <2>5. CASE \E i, j \in Node, v \in Value : Decide(i, v)
      BY <2>5 DEF IndAuto, StrConj_7, Decide
    <2>6. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next

  <1>11. QED
    BY <1>1, <1>2, <1>4, <1>6, <1>8, <1>9, <1>10
      DEF IndAuto
====
