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
theorem pair01 : Birth (0, 1, -1/2) (3, 3, 1, 0) 2 := by
  let p : Params := (0, 1, -1/2)
  let C : Cubic := ⟨2, 0, 1/2, -2/3, 0, 1/18, -1/3, 2/9, 1/9⟩
  let Q : Quartic := ⟨1/72, -5/144, -1/36, 1/12, 17/216⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-1/4) C.U z := by
    have he : psi (F p) (-1/4) C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=(-3/100)) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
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
    exact D.inside (D.poles (by norm_num [D,Cubic.gauge]))
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(-9/10)) (b:=(-4/5))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h0 : sad p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b0 (by norm_num)
    refine ⟨g0,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r1,b1,g1⟩ := bracket (p:=p) (a:=(3/10)) (b:=(2/5))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h1 : sad p r1 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b1 (by norm_num)
    refine ⟨g1,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r2,b2,g2⟩ := bracket (p:=p) (a:=5) (b:=(51/10))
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
  apply pair (tab.clean hi h₀ D hb)
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  rw [tab.lifted]
  simp [h01.ne,h12.ne,(h01.trans h12).ne]
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

set_option maxHeartbeats 3000000 in
theorem pair02 : Birth (0, 0, 1/3) (3, 3, 1, 0) 2 := by
  let p : Params := (0, 0, 1/3)
  let C : Cubic := ⟨53/25, 0, 8321/7500, -53/75, -1961/2500, 4399/337500, -8321/11250, -508747/562500, -8533/33750⟩
  let Q : Quartic := ⟨83/13500, 581/84375, 1003/33750, -943/140625, 583/67500⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-25/53) C.U z := by
    have he : psi (F p) (-25/53) C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=0) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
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
    exact D.inside (D.poles (by norm_num [D,Cubic.gauge]))
  let r0 : ℝ := -1
  have b0 : r0 ∈ Icc (-1) (-1) := ⟨le_rfl,le_rfl⟩
  have g0 : G p r0=0 := by norm_num [p,r0,G,u,c,h,n,d]
  have h0 : sad p r0 := by
    refine ⟨g0,?_⟩
    all_goals norm_num [r0,p,e,j,H,T,W,grad,u,c,h,n,d]
  obtain ⟨r1,b1,g1⟩ := bracket (p:=p) (a:=(-21/50)) (b:=(-41/100))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h1 : sad p r1 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b1 (by norm_num)
    refine ⟨g1,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r2,b2,g2⟩ := bracket (p:=p) (a:=(12/5)) (b:=(5/2))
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
  apply pair (tab.clean hi h₀ D hb)
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  rw [tab.lifted]
  simp [h01.ne,h12.ne,(h01.trans h12).ne]
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

set_option maxHeartbeats 3000000 in
theorem pair03 : Birth (-5, -1, 3/17) (1, 0, 1, 1) 2 := by
  let p : Params := (-5, -1, 3/17)
  let C : Cubic := ⟨-25/17, -125/17, 965/578, 2225/289, 35/2, 22675/29478, -51145/9826, -5095/578, -406255/29478⟩
  let Q : Quartic := ⟨22675/29478, 45350/14739, 26175/4913, -54050/14739, 32975/29478⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-1) C.U z := by
    have he : psi (F p) (-1) C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=(-1/2)) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  let D := C.gauge (origin p).1 (origin p).2.1 (by norm_num) hp
  have h₀ : Nonempty (Test (F p) 0) := by
    refine ⟨D.test (s:=1) (v:=(0, -1)) one_ne_zero (by simp) ?_⟩
    simp only [zero_add,one_mul]
    apply C.ray <;> norm_num [C,Cubic.lin,Cubic.quad,Cubic.top]
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  have hb : ∀ N : Network (F p), N.Interior := by
    intro N
    exact D.inside (D.poles (by norm_num [D,Cubic.gauge]))
  let r0 : ℝ := -1/4
  have b0 : r0 ∈ Icc (-1/4) (-1/4) := ⟨le_rfl,le_rfl⟩
  have g0 : G p r0=0 := by norm_num [p,r0,G,u,c,h,n,d]
  have h0 : neg p r0 ∧ (e p r0)^2 < 4*u p*j p r0 := by
    have hs : safe p r0 := by
      right
      refine ⟨D.test (s:=-1) (v:=(-1,0)) (by norm_num) (by simp) ?_⟩
      intro t ht
      simp [D,Cubic.gauge,C,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,pt,Y,H,p,r0,c,h,n]
      ring_nf
      positivity
    refine ⟨⟨g0,?_,?_,hs⟩,?_⟩
    all_goals norm_num [r0,p,e,j,H,T,W,grad,u,c,h,n,d]
  have tab : Table p ∅ ∅ {r0} := by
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
theorem pair04 : Birth (-4, -2, 1) (1, 1, 2, 1) 2 := by
  let p : Params := (-4, -2, 1)
  let C : Cubic := ⟨-3/2, -6, 3/8, 15/2, 27/2, 25/16, -3/2, -39/4, -25/2⟩
  let Q : Quartic := ⟨25/8, 93/16, 45/8, -27/4, 5⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-2/3) C.U z := by
    have he : psi (F p) (-2/3) C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=(-2)) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  let D := C.gauge (origin p).1 (origin p).2.1 (by norm_num) hp
  have h₀ : Nonempty (Test (F p) 0) := by
    refine ⟨D.test (s:=1) (v:=(0, -1)) one_ne_zero (by simp) ?_⟩
    simp only [zero_add,one_mul]
    apply C.ray <;> norm_num [C,Cubic.lin,Cubic.quad,Cubic.top]
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  have hb : ∀ N : Network (F p), N.Interior := by
    intro N
    exact D.inside (D.poles (by norm_num [D,Cubic.gauge]))
  let r0 : ℝ := -1
  have b0 : r0 ∈ Icc (-1) (-1) := ⟨le_rfl,le_rfl⟩
  have g0 : G p r0=0 := by norm_num [p,r0,G,u,c,h,n,d]
  have h0 : neg p r0 := by
    refine ⟨g0,?_,?_,.inl ?_⟩
    all_goals norm_num [r0,p,e,j,H,T,W,grad,u,c,h,n,d]
  obtain ⟨r1,b1,g1⟩ := bracket (p:=p) (a:=(1/5)) (b:=(3/10))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h1 : sad p r1 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b1 (by norm_num)
    refine ⟨g1,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r2,b2,g2⟩ := bracket (p:=p) (a:=(37/10)) (b:=(19/5))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h2 : pos p r2 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b2 (by norm_num)
    refine ⟨g2,?_,?_,.inl ?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  have h01 : r0 < r1 := lt_of_le_of_lt b0.2 (lt_of_lt_of_le (by norm_num) b1.1)
  have h12 : r1 < r2 := lt_of_le_of_lt b1.2 (lt_of_lt_of_le (by norm_num) b2.1)
  have tab : Table p {r1} {r2} {r0} := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      rcases three (by norm_num [p,u,c,h,n,d]) g0 g1 g2 h01 h12 hx with rfl|rfl|rfl <;> simp
    all_goals simp [h0,h1,h2]
  apply pair (tab.clean hi h₀ D hb)
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  rw [tab.lifted]
  simp
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

end Chambers.Pairs
