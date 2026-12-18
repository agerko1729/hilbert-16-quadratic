import PairsRoots261

/-! Exact certificates of order-two unfolding in the oscillator chart.
The cubic weighted divergence is checked by a Gram determinant.
Rational brackets certify the count and signs of all affine zeros. -/
open Set
noncomputable section
namespace Chambers.Pairs
open Divisor
open FourCycles.Focus.General (factor twist phase)

set_option maxHeartbeats 3000000 in
theorem pair09 : Birth (0, 0, 1) (3, 1, 1, 0) 2 := by
  let p : Params := (0, 0, 1)
  let C : Cubic := ⟨3/2, 0, 3/8, -1/2, 0, 5/48, -1/4, 1/6, -1/6⟩
  let Q : Quartic := ⟨5/24, -5/16, 5/24, 1/2, 7/18⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-2) C.U z := by
    have he : psi (F p) (-2) C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=(-1/5)) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  let D := C.gauge (origin p).1 (origin p).2.1 (by norm_num) hp
  have h₀ : Nonempty (Test (F p) 0) := by
    refine ⟨D.test (s:=1) (v:=(1, 0)) one_ne_zero (by simp) ?_⟩
    simp only [zero_add,one_mul]
    apply C.ray <;> norm_num [C,Cubic.lin,Cubic.quad,Cubic.top]
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  have hb : ∀ N : Network (F p), N.Interior := by
    intro N
    apply N.interior hi
    norm_num [p,F,u,c,h,n,d,leadingTag,Binary.leadingClass,Binary.resultant,Binary.orient]
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(39/10)) (b:=4)
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h0 : sad p r0 ∧ (e p r0)^2 < 4*u p*j p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b0 (by norm_num)
    refine ⟨⟨g0,?_⟩,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  have tab : Table p {r0} ∅ ∅ := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      rw [single g0 h0.2 hx]; simp
    all_goals simp [h0.1]
  apply pair (tab.clean hi h₀ D hb)
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  rw [tab.lifted]
  simp
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

set_option maxHeartbeats 3000000 in
theorem pair10 : Birth (-1/5, -2, -1/5) (3, 1, 1, 0) 2 := by
  let p : Params := (-1/5, -2, -1/5)
  let C : Cubic := ⟨-207/50, -207/250, -54129/125000, 44229/12500, -369/1000, 49473/6250000, 11926423/31250000, 286043/250000, -19599929/93750000⟩
  let Q : Quartic := ⟨1247819/156250000, 124434623/3515625000, 176218801/351562500, 10696862471/10546875000, 3111633683/4218750000⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-10/9) C.U z := by
    have he : psi (F p) (-10/9) C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=0) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  let D := C.gauge (origin p).1 (origin p).2.1 (by norm_num) hp
  have h₀ : Nonempty (Test (F p) 0) := by
    refine ⟨D.test (s:=1) (v:=(-1, -6)) one_ne_zero (by simp) ?_⟩
    simp only [zero_add,one_mul]
    apply C.ray <;> norm_num [C,Cubic.lin,Cubic.quad,Cubic.top]
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  have hb : ∀ N : Network (F p), N.Interior := by
    intro N
    apply N.interior hi
    norm_num [p,F,u,c,h,n,d,leadingTag,Binary.leadingClass,Binary.resultant,Binary.orient]
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(-394369/2500)) (b:=(-63099/400))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h0 : sad p r0 ∧ (e p r0)^2 < 4*u p*j p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b0 (by norm_num)
    refine ⟨⟨g0,?_⟩,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  have tab : Table p {r0} ∅ ∅ := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      rw [single g0 h0.2 hx]; simp
    all_goals simp [h0.1]
  apply pair (tab.clean hi h₀ D hb)
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  rw [tab.lifted]
  simp
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

set_option maxHeartbeats 3000000 in
theorem pair11 : Birth (2, -2, 1) (3, 2, 1, 1) 2 := by
  let p : Params := (2, -2, 1)
  let C : Cubic := ⟨-2, 4, -1, -6, 8, -14/3, -2, -14, 22/3⟩
  let Q : Quartic := ⟨7/3, -43/3, 39, -5/3, 8/3⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-1/2) C.U z := by
    have he : psi (F p) (-1/2) C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=0) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  let D := C.gauge (origin p).1 (origin p).2.1 (by norm_num) hp
  have h₀ : Nonempty (Test (F p) 0) := by
    refine ⟨D.test (s:=1) (v:=(0, 1)) one_ne_zero (by simp) ?_⟩
    simp only [zero_add,one_mul]
    apply C.ray <;> norm_num [C,Cubic.lin,Cubic.quad,Cubic.top]
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  have hb : ∀ N : Network (F p), N.Interior := by
    intro N
    exact D.inside (D.poles (by norm_num [D,Cubic.gauge]))
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(-187/50)) (b:=(-373/100))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h0 : neg p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b0 (by norm_num)
    refine ⟨g0,?_,?_,.inl ?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r1,b1,g1⟩ := bracket (p:=p) (a:=(-3/10)) (b:=(-1/5))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h1 : sad p r1 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b1 (by norm_num)
    refine ⟨g1,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  let r2 : ℝ := 1
  have b2 : r2 ∈ Icc 1 1 := ⟨le_rfl,le_rfl⟩
  have g2 : G p r2=0 := by norm_num [p,r2,G,u,c,h,n,d]
  have h2 : sad p r2 := by
    refine ⟨g2,?_⟩
    all_goals norm_num [r2,p,e,j,H,T,W,grad,u,c,h,n,d]
  have h01 : r0 < r1 := lt_of_le_of_lt b0.2 (lt_of_lt_of_le (by norm_num) b1.1)
  have h12 : r1 < r2 := lt_of_le_of_lt b1.2 (lt_of_lt_of_le (by norm_num) b2.1)
  have tab : Table p {r1,r2} ∅ {r0} := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      rcases three (by norm_num [p,u,c,h,n,d]) g0 g1 g2 h01 h12 hx with rfl|rfl|rfl <;> simp
    all_goals simp [h0,h1,h2]
  apply pair (tab.clean hi h₀ D hb)
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  rw [tab.lifted]
  simp [h12.ne]
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

set_option maxHeartbeats 3000000 in
theorem pair12 : Birth (0, -1, 3/2) (3, 2, 1, 1) 2 := by
  let p : Params := (0, -1, 3/2)
  let C : Cubic := ⟨-5/8, 0, 5/128, 5/24, 0, -595/9216, -5/192, -5/72, 5/48⟩
  let Q : Quartic := ⟨595/2304, 4165/18432, -1505/2304, -5/48, 1765/864⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) 4 C.U z := by
    have he : psi (F p) 4 C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=(-1/2)) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  let D := C.gauge (origin p).1 (origin p).2.1 (by norm_num) hp
  have h₀ : Nonempty (Test (F p) 0) := by
    refine ⟨D.test (s:=1) (v:=(-1, 0)) one_ne_zero (by simp) ?_⟩
    simp only [zero_add,one_mul]
    apply C.ray <;> norm_num [C,Cubic.lin,Cubic.quad,Cubic.top]
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  have hb : ∀ N : Network (F p), N.Interior := by
    intro N
    exact D.inside (D.poles (by norm_num [D,Cubic.gauge]))
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(-1733/1000)) (b:=(-433/250))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h0 : neg p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b0 (by norm_num)
    refine ⟨g0,?_,?_,.inl ?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  let r1 : ℝ := -3/2
  have b1 : r1 ∈ Icc (-3/2) (-3/2) := ⟨le_rfl,le_rfl⟩
  have g1 : G p r1=0 := by norm_num [p,r1,G,u,c,h,n,d]
  have h1 : sad p r1 := by
    refine ⟨g1,?_⟩
    all_goals norm_num [r1,p,e,j,H,T,W,grad,u,c,h,n,d]
  obtain ⟨r2,b2,g2⟩ := bracket (p:=p) (a:=1) (b:=2)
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
  apply pair (tab.clean hi h₀ D hb)
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  rw [tab.lifted]
  simp [h12.ne]
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

set_option maxHeartbeats 3000000 in
theorem pair13 : Birth (-3/4, 0, -1/2) (3, 2, 2, 0) 2 := by
  let p : Params := (-3/4, 0, -1/2)
  let C : Cubic := ⟨-9/100, -27/400, 693/64000, 93/40000, -9/2500, -6509/32000000, 4389/25600000, -4051/1000000, -38637/64000000⟩
  let Q : Quartic := ⟨149707/768000000, -7989013/1024000000, 112384981/768000000, -20379569/307200000, 9582949/1152000000⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-50/3) C.U z := by
    have he : psi (F p) (-50/3) C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=(1/1000)) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  let D := C.gauge (origin p).1 (origin p).2.1 (by norm_num) hp
  have h₀ : Nonempty (Test (F p) 0) := by
    refine ⟨D.test (s:=1) (v:=(-1, 0)) one_ne_zero (by simp) ?_⟩
    simp only [zero_add,one_mul]
    apply C.ray <;> norm_num [C,Cubic.lin,Cubic.quad,Cubic.top]
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  have hb : ∀ N : Network (F p), N.Interior := by
    intro N
    apply N.interior hi
    norm_num [p,F,u,c,h,n,d,leadingTag,Binary.leadingClass,Binary.resultant,Binary.orient]
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(2/5)) (b:=(1/2))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h0 : sad p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b0 (by norm_num)
    refine ⟨g0,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r1,b1,g1⟩ := bracket (p:=p) (a:=(17/5)) (b:=(7/2))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h1 : sad p r1 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b1 (by norm_num)
    refine ⟨g1,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r2,b2,g2⟩ := bracket (p:=p) (a:=(81/10)) (b:=(41/5))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h2 : pos p r2 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b2 (by norm_num)
    refine ⟨g2,?_,?_,.inl ?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  have h01 : r0 < r1 := lt_of_le_of_lt b0.2 (lt_of_lt_of_le (by norm_num) b1.1)
  have h12 : r1 < r2 := lt_of_le_of_lt b1.2 (lt_of_lt_of_le (by norm_num) b2.1)
  have tab : Table p {r0,r1} {r2} ∅ := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      rcases three (by norm_num [p,u,c,h,n,d]) g0 g1 g2 h01 h12 hx with rfl|rfl|rfl <;> simp
    all_goals simp [h0,h1,h2]
  apply pair (tab.clean hi h₀ D hb)
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  rw [tab.lifted]
  simp [h01.ne]
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

end Chambers.Pairs
