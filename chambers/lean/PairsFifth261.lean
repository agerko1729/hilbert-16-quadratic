import PairsGate261

/-! Exact certificates of order-two unfolding in the oscillator chart.
The cubic weighted divergence is checked by a Gram determinant.
Rational brackets certify the count and signs of all affine zeros. -/
open Set
noncomputable section
namespace Chambers.Pairs
open Divisor
open FourCycles.Focus.General (factor twist phase)

set_option maxHeartbeats 3000000 in
theorem pair17 : Birth (-3/2, -1, -1/4) (3, 1, 2, 1) 2 := by
  let p : Params := (-3/2, -1, -1/4)
  let C : Cubic := ⟨-33/16, -99/32, 879/2048, 2167/512, 9/4, -9757/98304, -28421/65536, -533/768, -34889/98304⟩
  let Q : Quartic := ⟨9757/2359296, -37807/1572864, 143803/2359296, 64361/2359296, 14839/3538944⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-4/3) C.U z := by
    have he : psi (F p) (-4/3) C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=(-3/1000)) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  let D := C.gauge (origin p).1 (origin p).2.1 (by norm_num) hp
  have h₀ : Nonempty (Test (F p) 0) := by
    refine ⟨D.test (s:=1) (v:=(-1, 0)) one_ne_zero (by simp) ?_⟩
    simp only [zero_add,one_mul]
    apply C.ray <;> norm_num [C,Cubic.lin,Cubic.quad,Cubic.top]
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(17/50)) (b:=(7/20))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have hh0 : neg p r0 ∧ 0 ≤ W p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b0 (by norm_num)
    refine ⟨⟨g0,?_,?_,.inl ?_⟩,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r1,b1,g1⟩ := bracket (p:=p) (a:=(27/50)) (b:=(11/20))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h1 : sad p r1 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b1 (by norm_num)
    refine ⟨g1,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r2,b2,g2⟩ := bracket (p:=p) (a:=(63/50)) (b:=(127/100))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have hh2 : pos p r2 ∧ 0 ≤ W p r2 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b2 (by norm_num)
    refine ⟨⟨g2,?_,?_,.inl ?_⟩,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  have h01 : r0 < r1 := lt_of_le_of_lt b0.2 (lt_of_lt_of_le (by norm_num) b1.1)
  have h12 : r1 < r2 := lt_of_le_of_lt b1.2 (lt_of_lt_of_le (by norm_num) b2.1)
  have tab : Table p {r1} {r2} {r0} := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      rcases three (by norm_num [p,u,c,h,n,d]) g0 g1 g2 h01 h12 hx with rfl|rfl|rfl <;> simp
    all_goals simp [hh0.1,h1,hh2.1]
  have hb : ∀ N : Network (F p), N.Interior := by
    refine tab.excludes (by simp [hh0.2,hh2.2]) hi D C.scales ?_ ?_ ?_ (v:=(-1,0)) (by simp) ?_
    · norm_num [D,Cubic.gauge,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top]
    · norm_num [D,Cubic.gauge]
    · norm_num [Gauge.safePower,Gauge.exponent,D,Cubic.gauge]
    apply C.meridian <;> norm_num [C,Cubic.lin,Cubic.quad,Cubic.top]
  apply pair (tab.clean hi h₀ D hb)
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  rw [tab.lifted]
  simp
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

set_option maxHeartbeats 3000000 in
theorem pair18 : Birth (2/3, 1/5, 1/2) (3, 1, 2, 1) 2 := by
  let p : Params := (2/3, 1/5, 1/2)
  let C : Cubic := ⟨57/125, -38/125, 6533/112500, -4598/46875, 1/25, 212648/52734375, -463843/63281250, 4678/2109375, -1239011/949218750⟩
  let Q : Quartic := ⟨1488536/2373046875, -236423137/28476562500, 98188903/3796875000, 1512197821/85429687500, 194736871/56953125000⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-25/6) C.U z := by
    have he : psi (F p) (-25/6) C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=(-13/10000)) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  let D := C.gauge (origin p).1 (origin p).2.1 (by norm_num) hp
  have h₀ : Nonempty (Test (F p) 0) := by
    refine ⟨D.test (s:=1) (v:=(0, -1)) one_ne_zero (by simp) ?_⟩
    simp only [zero_add,one_mul]
    apply C.ray <;> norm_num [C,Cubic.lin,Cubic.quad,Cubic.top]
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(-17/2)) (b:=(-42/5))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have hh0 : neg p r0 ∧ 0 ≤ W p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b0 (by norm_num)
    refine ⟨⟨g0,?_,?_,.inl ?_⟩,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r1,b1,g1⟩ := bracket (p:=p) (a:=(-109/100)) (b:=(-27/25))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h1 : sad p r1 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b1 (by norm_num)
    refine ⟨g1,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r2,b2,g2⟩ := bracket (p:=p) (a:=(-31/50)) (b:=(-61/100))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have hh2 : pos p r2 ∧ 0 ≤ W p r2 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b2 (by norm_num)
    refine ⟨⟨g2,?_,?_,.inl ?_⟩,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  have h01 : r0 < r1 := lt_of_le_of_lt b0.2 (lt_of_lt_of_le (by norm_num) b1.1)
  have h12 : r1 < r2 := lt_of_le_of_lt b1.2 (lt_of_lt_of_le (by norm_num) b2.1)
  have tab : Table p {r1} {r2} {r0} := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      rcases three (by norm_num [p,u,c,h,n,d]) g0 g1 g2 h01 h12 hx with rfl|rfl|rfl <;> simp
    all_goals simp [hh0.1,h1,hh2.1]
  have hb : ∀ N : Network (F p), N.Interior := by
    refine tab.excludes (by simp [hh0.2,hh2.2]) hi D C.scales ?_ ?_ ?_ (v:=(0,-1)) (by simp) ?_
    · norm_num [D,Cubic.gauge,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top]
    · norm_num [D,Cubic.gauge]
    · norm_num [Gauge.safePower,Gauge.exponent,D,Cubic.gauge]
    apply C.meridian <;> norm_num [C,Cubic.lin,Cubic.quad,Cubic.top]
  apply pair (tab.clean hi h₀ D hb)
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  rw [tab.lifted]
  simp
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

end Chambers.Pairs
