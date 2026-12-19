import SurgeGain261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
theorem work_add (s t:Slice):action q C r (s+t) m=action q C r s m+action q C r t m:=by
  simp only [work,K,a,b,Prod.fst_add,Prod.snd_add];ring
theorem work_neg (s:Slice):action q C r (-s) m= -action q C r s m:=by
  simp only [work,K,a,b,Prod.fst_neg,Prod.snd_neg];ring
theorem cost_add (s t:Slice):changeCost r (s+t)=changeCost r s+changeCost r t:=by
  simp only [changeCost,K,a,Prod.fst_add,Prod.snd_add];ring
theorem cost_neg (s:Slice):changeCost r (-s)= -changeCost r s:=by
  simp only [changeCost,K,a,Prod.fst_neg,Prod.snd_neg];ring
def edge (q C:ℝ) (r:Slice) (s:ℝ):=K r*(K r-s)/gap q C r
def slide (q C:ℝ) (r:Slice) (s:ℝ):=tilt q C r s+
    pick q r 1 (edge q C r s) (-edge q C r s*D₁ q C r) (-edge q C r s*H₁ q C r)
theorem slides (h:Area q C r) (hb:b r=0) (s:ℝ):Eqv q C r (fun m=>action q C r (slide q C r s) m-cubic r s m):=by
  refine blend (loop_shift h s) (act₁ h) 1 (edge q C r s) ?_
  intro z
  rw [slide,work_add,push h,effect,rem₁ h,hb]
  unfold D₁ H₁
  ring
theorem zero (h:Area q C r) (hb:b r=0) (hg:0<gap q C r) (s:ℝ):b (slide q C r s)=0:=by
  have hn:=sub_pos.mpr h.zone
  have ht:=base (s:=s) h hb
  change supplement q C r s+gain q C r s/(K r-1)+
    (-edge q C r s*H₁ q C r+ (-edge q C r s*D₁ q C r)/(K r-1))=0
  apply (mul_eq_zero.mp (show _*(K r-1)^2=0 from ?_)).resolve_right (sq_pos_of_pos hn).ne'
  rw [eq_div_iff hn.ne'] at ht
  have hu:edge q C r s*gap q C r=K r*(K r-s):=div_mul_cancel₀ _ hg.ne'
  have hv (x:ℝ):x/(K r-1)*(K r-1)=x:=div_mul_cancel₀ _ hn.ne'
  linear_combination ht-edge q C r s*h.bridge₁ hb+hu+
    (K r-1)*hv (gain q C r s)+(K r-1)*hv (-edge q C r s*D₁ q C r)
theorem value (h:Area q C r) (s:ℝ):changeCost r (slide q C r s)=gain q C r s-edge q C r s*D₁ q C r:=by
  rw [slide,cost_add,tilt,price h,price h];ring
theorem choose (h:Area q C r) (hg:b r=0 → 0<gap q C r) (s:ℝ):∃ v,
    (b r=0 → b v=0) ∧ (s<1 → 0<changeCost r v) ∧ (K r<s → changeCost r v<0) ∧
     Eqv q C r (fun m=>action q C r v m-cubic r s m):=by
  by_cases hb:b r=0
  · refine ⟨slide q C r s,fun _=>zero h hb (hg hb) s,?_,?_,slides h hb s⟩
    · intro hs
      rw [value h]
      have he:0<edge q C r s:=div_pos (mul_pos h.k (sub_pos.mpr (hs.trans h.zone))) (hg hb)
      exact sub_pos.mpr ((mul_neg_of_pos_of_neg he h.down).trans (below h hs).1)
    intro hs
    rw [value h]
    have he:edge q C r s<0:=div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.k (sub_neg.mpr hs)) (hg hb)
    exact sub_neg.mpr ((above h hs).1.trans (mul_pos_of_neg_of_neg he h.down))
  refine ⟨tilt q C r s,fun he=>(hb he).elim,?_,?_,loop_shift h s⟩
  · intro hs;rw [tilt,price h];exact (below h hs).1
  intro hs;rw [tilt,price h];exact (above h hs).1
end Chambers.Rock.Surge