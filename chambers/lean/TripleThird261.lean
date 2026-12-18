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
theorem order02 : ThirdOrder (9/7, -4/5, -4/5) (3, 0, 1, 1) := by
  let p : Params := (9/7, -4/5, -4/5)
  let C : Quintic := ⟨
    ⟨-101/25, 909/175, 17007/4375, -23836/1875, 1418/125, 8869/140625, 3271013/765625, -2898922/196875, 94044334/6890625⟩,
    ⟨122757113/9646875000, -210322/3515625, 2730391/76562500, -3812836732/516796875, 9047/1000⟩,
    -16455154369/1205859375000, -193096938749/5064609375000, -505412017/51679687500, 85037509763/2532304687500, -35217270533/434109375000, 75100340905483/25323046875000⟩
  let Q : Sextic := ⟨21786624384556/319703466796875, 1746905948544853/915038224151352, -1/2, -1/2,
    ⟨50352820383826789077758618587/2457343497107883113995781250000, 60447303452317/2685509121093750, 501402943684457/8056527363281250, 40757950127639/1342754560546875, 10683226503997/575466240234375⟩⟩
  have hp (z : Space) (hz : z.1 ≠ 0) : psi (F p) (-100/101) C.U z < 0 := by
    have he : psi (F p) (-100/101) C.U z = -Q.value z.1 := by
      rw [psi,C.D]
      simp [F,p,u,c,h,n,d,hom,Dulac.tau,C,Q,Quintic.U,Quintic.X,Quintic.Y,Quintic.top,
        Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Cubic.X,Cubic.Y,Sextic.value,Quartic.value]
      ring
    rw [he,neg_neg_iff_pos]
    apply Q.positive (t:=0) _ _ _ _ _ hz <;> norm_num [Q,Quartic.B,Quartic.D,Quartic.E]
  have hr (w : ℝ) (hw : 0 ≤ w) : 0 < C.U ((0, 1),w) := by
    simp [C,Quintic.U,Quintic.top,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Quartic.value]
    ring_nf
    positivity
  have hi : ¬badInfinity (F p) := by
    rw [infinity_regular_iff,leading_polynomial]
    norm_num [F,p,u,c,h,n,d,leadResultant,delta,Binary.resultant,Binary.delta]
  obtain ⟨r0,b0,g0⟩ := bracket (p:=p) (a:=(-13701/10000)) (b:=(-137/100))
    (by norm_num) (by norm_num [p,G,u,c,h,n,d])
  have w0 : 0 ≤ W p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b0 (by norm_num)
    dsimp [p,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K]
  have h0 : neg p r0 ∧ (e p r0)^2 < 4*u p*j p r0 := by
    obtain ⟨l,L,i,I,j',J,k,K⟩ := powers_neg b0 (by norm_num)
    refine ⟨⟨g0,?_,?_,.inl w0⟩,?_⟩
    all_goals (dsimp [p,e,j,H,T,W,grad,u,c,h,n,d]; ring_nf; linarith only [l,L,i,I,j',J,k,K])
  have tab : Table p ∅ ∅ {r0} := by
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

theorem triple02 : Birth (9/7, -4/5, -4/5) (3, 0, 1, 1) 3 := order02.gives

end Chambers.Pairs
