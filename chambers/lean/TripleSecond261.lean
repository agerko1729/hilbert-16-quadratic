import AscendRecord261
import DivisorDual261

/-! Exact order-three oscillator certificates, with fifth-degree
divisors controlling the other events. The row numbers refer to
the bands of the third-order weak focus locus. -/
open Set
noncomputable section
namespace Chambers.Pairs
open Divisor
open FourCycles.Focus.General (factor twist phase gain multiplier)

set_option maxHeartbeats 4000000 in
theorem order05 : ThirdOrder (-4/5, 1/5, 1/5) (3, 2, 1, 1) := by
  let p : Params := (-4/5, 1/5, 1/5)
  let C : Quintic := ⟨
    ⟨-1/5, -4/25, 157/10000, 19/125, -167/2000, -41/150000, -2669/125000, -839/50000, 2903/125000⟩,
    ⟨247/2343750, 2009/3750000, 12733/1250000, -2799/250000, 7/5000⟩,
    3463/31250000, -7904/29296875, -359/93750000, -282263/156250000, 22039/6250000, -1298021/781250000⟩
  let Q : Sextic := ⟨273577/156250000, -1830776/1367885, -1, 1,
    ⟨387557919003/133582519531250, -8453503/1171875000, 4856087/781250000, -2879127/1953125000, 89879/195312500⟩⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : psi (F p) 5 C.U z < 0 := by
    have he : psi (F p) 5 C.U z = -Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Quintic.U,Quintic.X,Quintic.Y,Quintic.top,
        Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Cubic.X,Cubic.Y,Sextic.value,Quartic.value]
      ring
    rw [he,neg_neg_iff_pos]
    apply Q.positive (t:=0) _ _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  have hr (w : ℝ) (hw : 0 ≤ w) : 0 < C.U ((-1, -1),w) := by
    simp [C,Quintic.U,Quintic.top,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Quartic.value]
    ring_nf
    positivity
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(-47/100)) (b:=(-469/1000))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h0 : neg p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b0 (by norm_num)
    refine ⟨g0,?_,?_,.inl ?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r1,b1,g1⟩ := bracket (p:=p) (a:=(-39/100)) (b:=(-19/50))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h1 : sad p r1 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b1 (by norm_num)
    refine ⟨g1,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r2,b2,g2⟩ := bracket (p:=p) (a:=(9/5)) (b:=(19/10))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h2 : sad p r2 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b2 (by norm_num)
    refine ⟨g2,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  have h01 : r0 < r1 := lt_of_le_of_lt b0.2 (lt_of_lt_of_le (by norm_num) b1.1)
  have h12 : r1 < r2 := lt_of_le_of_lt b1.2 (lt_of_lt_of_le (by norm_num) b2.1)
  have tab : Table p {r1,r2} ∅ {r0} := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      rcases three (by norm_num [p,u,c,h,n,d]) g0 g1 g2 h01 h12 hx with rfl|rfl|rfl <;> simp
    all_goals simp [h0,h1,h2]
  have hc : Hopf.Clean (F p) 0 := by
    apply tab.clean5 hi C (by norm_num) hp (by simp) hr
    left; norm_num [p,F,u,c,h,n,d,leadingTag,Binary.leadingClass,Binary.resultant,Binary.orient]
  refine ⟨hc,?_,?_,?_⟩
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  · rw [(Hopf.higher_formula (first p)).2,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase,gain,multiplier]
  rw [tab.lifted]
  simp [h12.ne]
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

set_option maxHeartbeats 4000000 in
theorem order06 : ThirdOrder (-8/9, -3/7, -3/7) (3, 1, 2, 1) := by
  let p : Params := (-8/9, -3/7, -3/7)
  let C : Quintic := ⟨
    ⟨-12/7, -32/21, 44642/38367, 44/21, 28/29, -103552/268569, -89284/83349, -38132/38367, -2213060/7251363⟩,
    ⟨3052741/48342420, 1346176/5639949, 24318703/72513630, 1182560/5639949, 1/20⟩,
    -2412026/592194645, -3052741/152278623, -65698958/1776583935, -1752997642/47967766245, -5912800/355316787, -148246747/47967766245⟩
  let Q : Sextic := ⟨1206013/14923305054, -44275618/10854117, 4, 1/5,
    ⟨2701232383922413/2915627383490531724, -18091257431/6043938546870, 956135338/335774363715, 10492637/95935532490, 23351/15227862300⟩⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : psi (F p) (-5/4) C.U z < 0 := by
    have he : psi (F p) (-5/4) C.U z = -Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Quintic.U,Quintic.X,Quintic.Y,Quintic.top,
        Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Cubic.X,Cubic.Y,Sextic.value,Quartic.value]
      ring
    rw [he,neg_neg_iff_pos]
    apply Q.positive (t:=(-3/100000)) _ _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  have hr (w : ℝ) (hw : 0 ≤ w) : 0 < C.U ((-1, 0),w) := by
    simp [C,Quintic.U,Quintic.top,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Quartic.value]
    ring_nf
    positivity
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(29/50)) (b:=(59/100))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have w0 : 0 ≤ W p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b0 (by norm_num)
    dsimp [p,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K]
  have h0 : neg p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b0 (by norm_num)
    refine ⟨g0,?_,?_,.inl w0⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r1,b1,g1⟩ := bracket (p:=p) (a:=(17/20)) (b:=(43/50))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h1 : sad p r1 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b1 (by norm_num)
    refine ⟨g1,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r2,b2,g2⟩ := bracket (p:=p) (a:=(14/5)) (b:=(29/10))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have w2 : 0 ≤ W p r2 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b2 (by norm_num)
    dsimp [p,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K]
  have h2 : pos p r2 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b2 (by norm_num)
    refine ⟨g2,?_,?_,.inl w2⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  have h01 : r0 < r1 := lt_of_le_of_lt b0.2 (lt_of_lt_of_le (by norm_num) b1.1)
  have h12 : r1 < r2 := lt_of_le_of_lt b1.2 (lt_of_lt_of_le (by norm_num) b2.1)
  have tab : Table p {r1} {r2} {r0} := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      rcases three (by norm_num [p,u,c,h,n,d]) g0 g1 g2 h01 h12 hx with rfl|rfl|rfl <;> simp
    all_goals simp [h0,h1,h2]
  have hc : Hopf.Clean (F p) 0 := by
    apply tab.clean5 hi C (by norm_num) hp (by simp) hr
    right; right; refine ⟨by norm_num,by norm_num,?_⟩
    simp [w0,w2]
  refine ⟨hc,?_,?_,?_⟩
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  · rw [(Hopf.higher_formula (first p)).2,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase,gain,multiplier]
  rw [tab.lifted]
  simp
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

set_option maxHeartbeats 4000000 in
theorem order07 : ThirdOrder (1/3, -1/6, -1/6) (3, 3, 1, 0) := by
  let p : Params := (1/3, -1/6, -1/6)
  let C : Quintic := ⟨
    ⟨1/6, -1/18, 947/607500, -13/162, -171/2500, 1061/10935000, -46403/32805000, -48977/10935000, -312803/98415000⟩,
    ⟨-193/17714700, -1061/8201250, 14737/110716875, -33959/73811250, -1/2500⟩,
    3391/318864600, 3667/191318760, 348767/3985807500, 788593/7174453500, -259769/1594323000, -589847/71744535000⟩
  let Q : Sextic := ⟨200069/1721868840, 659588/600207, -2, 1/2,
    ⟨8225715657799/15502165962748200, 263366939/387420489000, 33986141/25828032600, -73947493/64570081500, 39873911/172186884000⟩⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : psi (F p) 5 C.U z < 0 := by
    have he : psi (F p) 5 C.U z = -Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Quintic.U,Quintic.X,Quintic.Y,Quintic.top,
        Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Cubic.X,Cubic.Y,Sextic.value,Quartic.value]
      ring
    rw [he,neg_neg_iff_pos]
    apply Q.positive (t:=(-1/5000)) _ _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  have hr (w : ℝ) (hw : 0 ≤ w) : 0 < C.U ((3, -1),w) := by
    simp [C,Quintic.U,Quintic.top,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Quartic.value]
    ring_nf
    positivity
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(-23/10)) (b:=(-11/5))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h0 : sad p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b0 (by norm_num)
    refine ⟨g0,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r1,b1,g1⟩ := bracket (p:=p) (a:=(1/5)) (b:=(3/10))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h1 : sad p r1 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b1 (by norm_num)
    refine ⟨g1,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r2,b2,g2⟩ := bracket (p:=p) (a:=(4/5)) (b:=(9/10))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h2 : sad p r2 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b2 (by norm_num)
    refine ⟨g2,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  have h01 : r0 < r1 := lt_of_le_of_lt b0.2 (lt_of_lt_of_le (by norm_num) b1.1)
  have h12 : r1 < r2 := lt_of_le_of_lt b1.2 (lt_of_lt_of_le (by norm_num) b2.1)
  have tab : Table p {r0,r1,r2} ∅ ∅ := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      rcases three (by norm_num [p,u,c,h,n,d]) g0 g1 g2 h01 h12 hx with rfl|rfl|rfl <;> simp
    all_goals simp [h0,h1,h2]
  have hc : Hopf.Clean (F p) 0 := by
    apply tab.clean5 hi C (by norm_num) hp (by simp) hr
    left; norm_num [p,F,u,c,h,n,d,leadingTag,Binary.leadingClass,Binary.resultant,Binary.orient]
  refine ⟨hc,?_,?_,?_⟩
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  · rw [(Hopf.higher_formula (first p)).2,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase,gain,multiplier]
  rw [tab.lifted]
  simp [h01.ne,h12.ne,(h01.trans h12).ne]
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

theorem triple05 : Birth (-4/5, 1/5, 1/5) (3, 2, 1, 1) 3 := order05.gives
theorem triple06 : Birth (-8/9, -3/7, -3/7) (3, 1, 2, 1) 3 := order06.gives
theorem triple07 : Birth (1/3, -1/6, -1/6) (3, 3, 1, 0) 3 := order07.gives

end Chambers.Pairs
