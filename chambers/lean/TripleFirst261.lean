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
theorem order03 : ThirdOrder (0, -1/3, -1/3) (3, 1, 1, 0) := by
  let p : Params := (0, -1/3, -1/3)
  let C : Quintic := ⟨
    ⟨-1/3, 0, 1601/90000, 1/9, 1289/10000, 1207/810000, -1601/135000, 1601/270000, 6601/405000⟩,
    ⟨2909/2430000, -1207/810000, 11/27000, 21601/2430000, 11/2500⟩,
    -383/3645000, -2909/1822500, -671/303750, -113/7290000, 419/291600, -1381/2430000⟩
  let Q : Sextic := ⟨383/437400, 8499/1915, 2, -3/2,
    ⟨13854467/2094052500, 28771/2187000, 61591/4374000, -40763/2187000, 36859/8748000⟩⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : psi (F p) (-5) C.U z < 0 := by
    have he : psi (F p) (-5) C.U z = -Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Quintic.U,Quintic.X,Quintic.Y,Quintic.top,
        Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Cubic.X,Cubic.Y,Sextic.value,Quartic.value]
      ring
    rw [he,neg_neg_iff_pos]
    apply Q.positive (t:=(-9/2500)) _ _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  have hr (w : ℝ) (hw : 0 ≤ w) : 0 < C.U ((-2, -1),w) := by
    simp [C,Quintic.U,Quintic.top,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Quartic.value]
    ring_nf
    positivity
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(-77/20)) (b:=(-96/25))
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
  have hc : Hopf.Clean (F p) 0 := by
    apply tab.clean5 hi C (by norm_num) hp (by simp) hr
    left; norm_num [p,F,u,c,h,n,d,leadingTag,Binary.leadingClass,Binary.resultant,Binary.orient]
  refine ⟨hc,?_,?_,?_⟩
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  · rw [(Hopf.higher_formula (first p)).2,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase,gain,multiplier]
  rw [tab.lifted]
  simp
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

set_option maxHeartbeats 4000000 in
theorem order04 : ThirdOrder (-1/3, -1, -1) (3, 0, 2, 0) := by
  let p : Params := (-1/3, -1, -1)
  let C : Quintic := ⟨
    ⟨-9/2, -3/2, 847/150, 23/4, 62/25, -2933/1800, -16093/2700, -1231/180, -29423/16200⟩,
    ⟨263/1944, 2933/2160, 668761/194400, 112889/32400, 63/50⟩,
    -2887/291600, -2893/34992, -62531/233280, -2072161/2099520, -296597/291600, -1136789/2624400⟩
  let Q : Sextic := ⟨20209/4723920, 420677/60627, -10, -2,
    ⟨599583199829/3436765174080, -7600343/21257640, 25248317/56687040, 2710751/14171760, 154253/1574640⟩⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : psi (F p) (-10/9) C.U z < 0 := by
    have he : psi (F p) (-10/9) C.U z = -Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Quintic.U,Quintic.X,Quintic.Y,Quintic.top,
        Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Cubic.X,Cubic.Y,Sextic.value,Quartic.value]
      ring
    rw [he,neg_neg_iff_pos]
    apply Q.positive (t:=0) _ _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  have hr (w : ℝ) (hw : 0 ≤ w) : 0 < C.U ((-1, 0),w) := by
    simp [C,Quintic.U,Quintic.top,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Quartic.value]
    ring_nf
    positivity
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(653/50)) (b:=(1307/100))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have w0 : 0 ≤ W p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b0 (by norm_num)
    dsimp [p,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K]
  have h0 : pos p r0 ∧ (e p r0)^2 < 4*u p*j p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_pos b0 (by norm_num)
    refine ⟨⟨g0,?_,?_,.inl w0⟩,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  have tab : Table p ∅ {r0} ∅ := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      rw [single g0 h0.2 hx]; simp
    all_goals simp [h0.1]
  have hc : Hopf.Clean (F p) 0 := by
    apply tab.clean5 hi C (by norm_num) hp (by simp) hr
    right; right; refine ⟨by norm_num,by norm_num,?_⟩
    simp [w0]
  refine ⟨hc,?_,?_,?_⟩
  · rw [(Hopf.higher_formula (first p)).1,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase]
  · rw [(Hopf.higher_formula (first p)).2,model]
    norm_num [p,osc,u,c,h,n,d,factor,twist,phase,gain,multiplier]
  rw [tab.lifted]
  simp
  norm_num [p,F,u,c,h,n,d,angularTag,Binary.angularClass,Binary.delta]

theorem triple03 : Birth (0, -1/3, -1/3) (3, 1, 1, 0) 3 := order03.gives
theorem triple04 : Birth (-1/3, -1, -1) (3, 0, 2, 0) 3 := order04.gives

end Chambers.Pairs
