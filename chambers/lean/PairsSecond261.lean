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
theorem pair05 : Birth (3, 1, -1) (1, 1, 1, 0) 2 := by
  let p : Params := (3, 1, -1)
  let C : Cubic := ⟨1/5, -3/5, 1/25, -29/75, 2/5, -179/1125, -49/375, 53/225, -103/375⟩
  let Q : Quartic := ⟨4117/1125, 28/225, 442/1125, 3332/1125, 8207/3375⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) 5 C.U z := by
    have he : psi (F p) 5 C.U z = Q.value z.1 := by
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
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(-2/5)) (b:=(-3/10))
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
theorem pair06 : Birth (-6, -1/3, 1/5) (1, 1, 1, 0) 2 := by
  let p : Params := (-6, -1/3, 1/5)
  let C : Cubic := ⟨-1/15, -2/5, 1/15, 1/25, 0, 146/3375, -4/75, 1/25, -31/375⟩
  let Q : Quartic := ⟨146/3375, 584/10125, 61/1125, 22/375, 107/1125⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-1) C.U z := by
    have he : psi (F p) (-1) C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=0) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  let D := C.gauge (origin p).1 (origin p).2.1 (by norm_num) hp
  have h₀ : Nonempty (Test (F p) 0) := by
    refine ⟨D.test (s:=1) (v:=(-1, -1)) one_ne_zero (by simp) ?_⟩
    simp only [zero_add,one_mul]
    apply C.ray <;> norm_num [C,Cubic.lin,Cubic.quad,Cubic.top]
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  have hb : ∀ N : Network (F p), N.Interior := by
    intro N
    exact D.inside (D.poles (by norm_num [D,Cubic.gauge]))
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(2/5)) (b:=(1/2))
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
theorem pair07 : Birth (2, 2/5, -1/3) (1, 2, 1, 1) 2 := by
  let p : Params := (2, 2/5, -1/3)
  let C : Cubic := ⟨1/10, -1/5, 3/200, -1/15, 0, -173/10800, -17/1000, -1/75, -19/1350⟩
  let Q : Quartic := ⟨173/3375, -5737/270000, -19/2250, -601/33750, 49/1350⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) 2 C.U z := by
    have he : psi (F p) 2 C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=(-3/100)) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  let D := C.gauge (origin p).1 (origin p).2.1 (by norm_num) hp
  have h₀ : Nonempty (Test (F p) 0) := by
    refine ⟨D.test (s:=1) (v:=(1, -1)) one_ne_zero (by simp) ?_⟩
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
  obtain ⟨r1,b1,g1⟩ := bracket (p:=p) (a:=(169/200)) (b:=(423/500))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h1 : neg p r1 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b1 (by norm_num)
    refine ⟨g1,?_,?_,.inl ?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  let r2 : ℝ := 1
  have b2 : r2 ∈ Icc 1 1 := ⟨le_rfl,le_rfl⟩
  have g2 : G p r2=0 := by norm_num [p,r2,G,u,c,h,n,d]
  have h2 : sad p r2 := by
    refine ⟨g2,?_⟩
    all_goals norm_num [r2,p,e,j,H,T,W,grad,u,c,h,n,d]
  have h01 : r0 < r1 := lt_of_le_of_lt b0.2 (lt_of_lt_of_le (by norm_num) b1.1)
  have h12 : r1 < r2 := lt_of_le_of_lt b1.2 (lt_of_lt_of_le (by norm_num) b2.1)
  have tab : Table p {r0,r2} ∅ {r1} := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      rcases three (by norm_num [p,u,c,h,n,d]) g0 g1 g2 h01 h12 hx with rfl|rfl|rfl <;> simp
    all_goals simp [h0,h1,h2]
  apply pair (tab.clean hi h₀ D hb)
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  rw [tab.lifted]
  simp [(h01.trans h12).ne]
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

set_option maxHeartbeats 3000000 in
theorem pair08 : Birth (-6, -4/5, 1/2) (1, 2, 1, 1) 2 := by
  let p : Params := (-6, -4/5, 1/2)
  let C : Cubic := ⟨-2/5, -12/5, 1/50, 76/75, 2, 1451/2250, -4/75, 118/1125, -659/1125⟩
  let Q : Quartic := ⟨10157/22500, 39919/90000, 62557/45000, -619/11250, 47711/135000⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-1/4) C.U z := by
    have he : psi (F p) (-1/4) C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=0) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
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
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(-53/10)) (b:=(-26/5))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h0 : sad p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b0 (by norm_num)
    refine ⟨g0,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r1,b1,g1⟩ := bracket (p:=p) (a:=(-321/100)) (b:=(-16/5))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h1 : neg p r1 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b1 (by norm_num)
    refine ⟨g1,?_,?_,.inl ?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r2,b2,g2⟩ := bracket (p:=p) (a:=(1/5)) (b:=(3/10))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h2 : sad p r2 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b2 (by norm_num)
    refine ⟨g2,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  have h01 : r0 < r1 := lt_of_le_of_lt b0.2 (lt_of_lt_of_le (by norm_num) b1.1)
  have h12 : r1 < r2 := lt_of_le_of_lt b1.2 (lt_of_lt_of_le (by norm_num) b2.1)
  have tab : Table p {r0,r2} ∅ {r1} := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      rcases three (by norm_num [p,u,c,h,n,d]) g0 g1 g2 h01 h12 hx with rfl|rfl|rfl <;> simp
    all_goals simp [h0,h1,h2]
  apply pair (tab.clean hi h₀ D hb)
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  rw [tab.lifted]
  simp [(h01.trans h12).ne]
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

end Chambers.Pairs
