import StressMerit261
import StressStride261
/-! A weighted product excludes all the bad algebraic
walls for a maximizing outward continuation. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open SecPair.Base
open Bench (bias)
variable {P : Par} {K : Set Par} {s : Diff}
def bronze (P : Par) := P.a*W₀ P*gap P
def bRate (P : Par) (s : Diff) :=
  (a' P s*W₀ P+P.a*w' P s)*gap P+P.a*W₀ P*g' P s
theorem bCont : Continuous bronze := (cont_a.mul cont_rad).mul cont_gap
theorem bChange : HasDerivAt (fun t=>bronze (line P s t)) (bRate P s) 0 := by
  exact vary_prod _ _ (F:=fun p=>p.a*W₀ p) (G:=gap) (vary_prod _ _ (vary_a ..) (vary_width ..)) (vary_gap ..)
theorem bSpeed (P : Par) : Continuous (bRate P) := by
  unfold bRate g' w' a' u' x' r' Diff.B Diff.C Diff.H Diff.W;fun_prop
theorem bPos (w : Lobe P) : 0<bronze P :=
  mul_pos (mul_pos w.peg w.wp) (sub_pos.mpr w.definite)
theorem Box.valid (h : Box P) (hv : 0<bronze P) : Lobe P := by
  have ha:=pos_of_mul_pos_left hv h.angle
  have hw:=pos_of_mul_pos_right ha h.up
  have hg:=pos_of_mul_pos_right hv ha.le
  unfold W₀ at hw
  exact ⟨sub_pos.mp hg,pos_of_mul_pos_left ha h.width,by linarith only [hw]⟩

theorem cont_L : Continuous L := by
  unfold L Bench.lamp;exact (cont_trace.mul continuous_snd.fst).add cont_bias
theorem cont_D : Continuous D := by
  unfold D bias a SecWeak.A d x u r v;fun_prop
theorem Box.stride_cont (h : Box P) :
    ContinuousAt (fun p:Par×ℝ=>stride p.1 p.2) (P,0) := by
  have hl:=(h.foot (le_rfl : (0:ℝ)≤0)).ne'
  have ht:=h.hot.ne'
  have hh:=cont_bias
  have hi:=cont_L
  have hd:=cont_D
  unfold stride force prescribe d x r u v;fun_prop (disch:=assumption)
theorem speed_cont (h : root P≠0) :
    ContinuousAt (fun z:Par×Diff=>a' z.1 z.2) (P,s) ∧
    ContinuousAt (fun z:Par×Diff=>g' z.1 z.2) (P,s) ∧
    ContinuousAt (fun z:Par×Diff=>w' z.1 z.2) (P,s) ∧
    ContinuousAt (fun z:Par×Diff=>y' z.1 z.2) (P,s) := by
  unfold a' g' w' y' u' x' r' root Diff.B Diff.H Diff.C Diff.W x r u at *
  exact ⟨by fun_prop,by fun_prop (disch:=assumption),by fun_prop (disch:=assumption),by fun_prop (disch:=assumption)⟩
theorem Box.stretch_cont (h : Box P) : ContinuousAt stretch P := by
  have hd:=(sq_pos_of_pos h.I_pos).ne'
  have hh:=cont_L
  have ha:=cont_a
  have hw:=cont_rad
  unfold stretch x r;fun_prop (disch:=assumption)
theorem bBound (hK : IsCompact K) (h : ∀p∈K,Box p ∧ 0<p.first) :
    Bound K bronze (fun p=>bRate p (stride p 0)) := by
  have hp : ∀p∈K, ContinuousAt (fun p=>a' p (stride p 0)) p ∧ ContinuousAt (fun p=>g' p (stride p 0)) p := by
    intro p hp
    obtain ⟨hh,hf⟩:=h _ hp
    have ht : ContinuousAt (fun p:Par=>(p,stride p 0)) p := continuousAt_id.prodMk
      (hh.stride_cont.comp (f:=fun q:Par=>(q,(0:ℝ))) (continuousAt_id.prodMk continuousAt_const))
    have he:=speed_cont (s:=stride p 0) (hh.root_pos (hh.other_neg (.inr hf))).ne'
    exact ⟨he.1.comp (f:=fun p:Par=>(p,stride p 0)) ht,he.2.1.comp (f:=fun p:Par=>(p,stride p 0)) ht⟩
  have h₁:=bound hK cont_a.continuousOn (fun q hq=>(hp q hq).1.continuousWithinAt)
    (fun _ hk=>(h _ hk).1.up) (fun _ hk=>(h _ hk).1.lifts (h _ hk).2)
  have h₂:=bound hK cont_gap.continuousOn (fun q hq=>(hp q hq).2.continuousWithinAt)
    (fun _ hk=>(h _ hk).1.angle) (fun _ hk=>(h _ hk).1.opens (h _ hk).2)
  have h₃:=bounded_factor hK (fun q hq=>(h q hq).1.stretch_cont.continuousWithinAt)
    (fun _ hk=>(h _ hk).1.width) (fun _ hk=>(h _ hk).1.radial (h _ hk).2)
  exact (h₁.prod h₃ (fun _ hk=>(h _ hk).1.up) (fun _ hk=>(h _ hk).1.width)).prod h₂
    (fun _ hk=>mul_nonneg (h _ hk).1.up (h _ hk).1.width) (fun _ hk=>(h _ hk).1.angle)
theorem bStrict {c : ℝ} (h : Box P) (hf : 0<P.first) (hw : 0<bronze P)
    (hb : 0≤bRate P (stride P 0)+c*bronze P) :
    ∃s, pos P s ∧ s.C=1 ∧ 0<f' P s ∧ 0<bRate P s+(c+1)*bronze P := by
  have hc : ContinuousAt (fun t:ℝ=>stride P t) 0 :=
    h.stride_cont.comp (f:=fun t:ℝ=>(P,t)) (continuousAt_const.prodMk continuousAt_id)
  have ht := ((bSpeed P).continuousAt.comp hc).eventually_const_lt
    (show -((c+1)*bronze P)<bRate P (stride P 0) by linarith only [hb,hw])
  obtain ⟨t,ht,hu⟩:=((show ∀ᶠt in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).and (ht.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,h.strict hf ht,rfl,h.fwd hf ht.le,by change -_<bRate P (stride P t) at hu;linarith only [hu]⟩
end Chambers.Fence.Crowd.Stress
