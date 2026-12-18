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
theorem pair19 : Birth (-20/121, -512/213, -1/104) (3, 3, 1, 0) 2 := by
  let p : Params := (-20/121, -512/213, -1/104)
  let C : Cubic := ⟨-2292689/476268, -11463445/14407107, -708269932961615027/8169747855827912640, 170944861259851/41169864220056, -1177/8815, 1767539875469443482127/5836484207699172445841280, 7112893585128236880216037/88276823641449983243349360, 46455153535538725069/130511721996850904424, -8323487266336421130834019/529660941848699899460096160⟩
  let Q : Quartic := ⟨474214082623845571284625019/1564406557844320023045340018176, 1992354894128413207413701714663/757172773996650891153944568797184, 4170979619584721074638953453/130367213153693335253778334848, 84578724266939490300717611075/2957706148424417543570095971864, 79887919153924654152065103719/1564406557844320023045340018176⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-215/214) C.U z := by
    have he : psi (F p) (-215/214) C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=0) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  let D := C.gauge (origin p).1 (origin p).2.1 (by norm_num) hp
  have h₀ : Nonempty (Test (F p) 0) := by
    refine ⟨D.test (s:=1) (v:=(-1, -28)) one_ne_zero (by simp) ?_⟩
    simp only [zero_add,one_mul]
    apply C.ray <;> norm_num [C,Cubic.lin,Cubic.quad,Cubic.top]
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  have hb : ∀ N : Network (F p), N.Interior := by
    intro N
    apply N.interior hi
    norm_num [p,F,u,c,h,n,d,leadingTag,Binary.leadingClass,Binary.resultant,Binary.orient]
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(-73)) (b:=(-72))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h0 : sad p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b0 (by norm_num)
    refine ⟨g0,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r1,b1,g1⟩ := bracket (p:=p) (a:=(1/100)) (b:=(11/1000))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h1 : sad p r1 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b1 (by norm_num)
    refine ⟨g1,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r2,b2,g2⟩ := bracket (p:=p) (a:=(19/100)) (b:=(1/5))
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
theorem pair20 : Birth (-15/17, 17/16, 1/12) (3, 2, 1, 1) 2 := by
  let p : Params := (-15/17, 17/16, 1/12)
  let C : Cubic := ⟨399/184, 5985/3128, -34747937/29353152, 68761/35972, 91/138, 480795/105901568, 2884078771/16202939904, -1325639/2589984, -1854302023/12152204928⟩
  let Q : Quartic := ⟨42332855/7201306624, 14725612085/1101799913472, -2021541347/194435278848, 151748127469/3305399740416, 21057465065/97217639424⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : 0 < psi (F p) (-23/21) C.U z := by
    have he : psi (F p) (-23/21) C.U z = Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,
        Cubic.X,Cubic.Y,Quartic.value]
      ring
    rw [he]
    apply Q.positive (t:=(-1/50)) _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  let D := C.gauge (origin p).1 (origin p).2.1 (by norm_num) hp
  have h₀ : Nonempty (Test (F p) 0) := by
    refine ⟨D.test (s:=1) (v:=(-2, 7)) one_ne_zero (by simp) ?_⟩
    simp only [zero_add,one_mul]
    apply C.ray <;> norm_num [C,Cubic.lin,Cubic.quad,Cubic.top]
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  have hb : ∀ N : Network (F p), N.Interior := by
    intro N
    apply N.interior hi
    norm_num [p,F,u,c,h,n,d,leadingTag,Binary.leadingClass,Binary.resultant,Binary.orient]
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(-6/25)) (b:=(-23/100))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h0 : neg p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b0 (by norm_num)
    refine ⟨g0,?_,?_,.inl ?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r1,b1,g1⟩ := bracket (p:=p) (a:=(-7/50)) (b:=(-13/100))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have h1 : sad p r1 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b1 (by norm_num)
    refine ⟨g1,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  obtain ⟨r2,b2,g2⟩ := bracket (p:=p) (a:=(5021/2000)) (b:=(12553/5000))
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

end Chambers.Pairs
