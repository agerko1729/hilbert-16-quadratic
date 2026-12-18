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
theorem pair14 : Birth (-1, 2, 1/2) (3, 0, 2, 0) 2 := by
  let p : Params := (-1, 2, 1/2)
  let C : Cubic := ⟨22/5, 22/5, -44/15, 737/75, 22/5, 22/375, -44/225, -319/225, 5423/3375⟩
  let Q : Quartic := ⟨77/500, -4213/4500, 253/360, 6457/6750, 237017/27000⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-5/4) C.U z := by
    have he : psi (F p) (-5/4) C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=(-3/5)) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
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
    apply D.inside
    refine ⟨1,?_⟩
    rintro ⟨x,y⟩ hs
    obtain ⟨ha,_,ht,hp'⟩ := Equator.data hs
    change x^2+y^2=1 at ha
    have hh : y*(x^2-4*x*y-5/3*y^2)=0 := by
      simp [p,F,u,c,h,n,d,ang,hom] at ht
      linear_combination ht
    rcases mul_eq_zero.mp hh with rfl|hh
    · simp [p,F,u,c,h,n,d,turn,radial,hom] at hp'
      nlinarith only [hp',sq_nonneg (x^3)]
    have hn : y ≠ 0 := by intro he; rw [he] at ha hh; linarith
    have ht' : turn (F p) (x,y) = -2*(x-2*y) := by
      simp [p,F,u,c,h,n,d,turn]
      linear_combination 3*x*hh-2*(x-2*y)*ha
    have he : D.U ((x,y),0) = y^2*((-1309/1125)*(x-2*y)-(737/1125)*y) := by
      simp [D,Cubic.gauge,C,Cubic.U,Cubic.top]
      linear_combination (22/375*x+44/1125*y)*hh
    have hw : 0 < ((-1309/1125)*(x-2*y)-(737/1125)*y)*(-2*(x-2*y)) := by
      nlinarith only [hh,sq_nonneg (x-y),sq_pos_of_ne_zero hn]
    rw [ht',he,one_mul,mul_assoc]
    exact mul_pos (sq_pos_of_ne_zero hn) hw
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(2227/1000)) (b:=(557/250))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h0 : pos p r0 ∧ (e p r0)^2 < 4*u p*j p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b0 (by norm_num)
    refine ⟨⟨g0,?_,?_,.inl ?_⟩,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  have tab : Table p ∅ {r0} ∅ := by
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
theorem pair15 : Birth (-1, 0, -1) (3, 0, 1, 1) 2 := by
  let p : Params := (-1, 0, -1)
  let C : Cubic := ⟨-24/7, -24/7, 32/21, 464/49, 8/21, 272/1029, -1408/441, -544/147, 25072/9261⟩
  let Q : Quartic := ⟨340/1029, -1334/1029, 138/49, -162/343, 22/343⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-7/8) C.U z := by
    have he : psi (F p) (-7/8) C.U z = Q.value z.1 := by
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
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(61/100)) (b:=(31/50))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h0 : neg p r0 ∧ (e p r0)^2 < 4*u p*j p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b0 (by norm_num)
    refine ⟨⟨g0,?_,?_,.inl ?_⟩,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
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
theorem pair16 : Birth (2, 3, -1) (3, 1, 2, 1) 2 := by
  let p : Params := (2, 3, -1)
  let C : Cubic := ⟨4, -8, 2/3, -76/3, 24, 16/9, -28/9, 460/9, -676/27⟩
  let Q : Quartic := ⟨4, -58/3, 194/3, 191/9, 82/9⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-3/4) C.U z := by
    have he : psi (F p) (-3/4) C.U z = Q.value z.1 := by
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
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(-16/5)) (b:=(-31/10))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h0 : neg p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b0 (by norm_num)
    refine ⟨g0,?_,?_,.inl ?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r1,b1,g1⟩ := bracket (p:=p) (a:=(-2/5)) (b:=(-3/10))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h1 : sad p r1 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b1 (by norm_num)
    refine ⟨g1,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r2,b2,g2⟩ := bracket (p:=p) (a:=(1/2)) (b:=(51/100))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h2 : pos p r2 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b2 (by norm_num)
    refine ⟨g2,?_,?_,.inl ?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  have h01 : r0 < r1 := by linarith only [b0.2,b1.1]
  have h12 : r1 < r2 := by linarith only [b1.2,b2.1]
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
