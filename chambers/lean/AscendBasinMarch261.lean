import AscendBasinPatch261
import AscendBasinTail261

/-! Uniform continuation on a connected parameter set.
At a strong mark only the two interior displacement
tests need to be carried. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles (Params)
open Bautin (model)
variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [PreconnectedSpace X]
    {q : X → Params} {a : X → Plane} {I J : X → ℝ}

theorem continue_tall (hq : Continuous (fun s => code (q s))) (ha : Continuous a)
    (hi : Continuous I) (hj : Continuous J) (hs : ∀ s,0<I s ∧ I s<J s)
    (hw : ∀ s,tall (q s) (a s) (J s) ∨ Tests (q s) (a s) (I s) (J s))
    {s : X} (h₀ : tall (q s) (a s) (J s)) (t : X) : tall (q t) (a t) (J t) := by
  let V := {s | tall (q s) (a s) (J s)}
  have H (u) : Index (q u) := (hw u).elim (fun h => h.2.1.toIndex) (fun h => h.index)
  have hc (u : X) : ContinuousAt (fun s => (model (q s),a s)) u := by
    have hv : ContinuousAt (fun s => model (q s)) u := (model_cont (v:=code (q u)) (H u)).comp_of_eq
      (hq.continuousAt (x:=u)) rfl
    exact hv.prodMk ha.continuousAt
  have ho : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    have ht : tall (q u) (a u) (J u) := hu
    have he := ht.2.2.2.choose.low.zero
    filter_upwards [(ht.test (hs u).1 (hs u).2).keep he (hs u).2 (hc u).tendsto (hi.tendsto u) (hj.tendsto u)]
      with z hz
    exact (hw z).elim id (fun h => hz.make h)
  have hd : IsClosed V := by
    apply isClosed_of_closure_subset
    intro u hu
    rcases hw u with hu|h
    · exact hu
    obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp hu
    have hh := hlim.mono_left Peak.tail_le
    apply tall.closed (l:=Peak.tail) (q:=q ∘ v) (a:=a ∘ v) (j:=J ∘ v) h _
      ((hc u).tendsto.comp hh) ((hj.tendsto u).comp hh) hv
    exact Area.closed (l:=atTop) (q:=q ∘ v) h.index ((hq.tendsto u).comp hlim)
      (Eventually.of_forall fun n => (hv n).2.1)
  have he : V=univ := IsClopen.eq_univ ⟨hd,ho⟩ ⟨s,h₀⟩
  exact show t∈V from he.symm ▸ mem_univ _

namespace Shear
variable {p : Params} {m : Plane} {u s : ℝ}
theorem code_cont (h : 1<p.A) (hs : 0<s) : ContinuousAt (fun t => code (push p t)) s := by
  have he := N_pos h hs
  have ha := zero_lt_one.trans h
  have hc : ContinuousAt (N p) s := by unfold N A;fun_prop (disch := positivity)
  simp only [code,push,base,ε,A]
  fun_prop (disch := positivity)
theorem send_cont (h : 1<p.A) (hs : 0<s) : ContinuousAt (fun t => send p t m) s := by
  have := zero_lt_one.trans h
  simp only [coords,N,A]
  fun_prop (disch := positivity)

theorem sweep {i j : ℝ} (hi : 0 < i) (hj : i < j) (h₀ : tall p m j) (hu : 0<u) (ht : u≤1)
    (hh : ∀ s∈Ico u 1,Tests (push p s) (send p s m) (s*i) (s*j)) :
    tall (push p u) (send p u m) (u*j) ∧ JoinedIn U (model p) (model (push p u)) := by
  let Y := Icc u 1
  have : PreconnectedSpace Y := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have ha : 1<p.A := by linarith only [h₀.2.1.large]
  have hs (v : Y) : 0<(v:ℝ) := hu.trans_le v.property.1
  have hq : Continuous (fun v : Y => code (push p v)) := continuous_iff_continuousAt.mpr
    (fun v => (code_cont ha (hs v)).comp continuousAt_subtype_val)
  have hm : Continuous (fun v : Y => send p v m) := continuous_iff_continuousAt.mpr
    (fun v => (send_cont ha (hs v)).comp continuousAt_subtype_val)
  have hf : tall (push p 1) (send p 1 m) (1*j) := by simpa [h₀.2.1.pos.ne']
  have he (v : Y) : tall (push p v) (send p v m) ((v:ℝ)*j) := by
    refine continue_tall (s:=(⟨1,ht,le_rfl⟩:Y)) (I:=fun v : Y => (v:ℝ)*i)
      hq hm (by fun_prop) (by fun_prop) (fun v => ⟨mul_pos (hs v) hi,mul_lt_mul_of_pos_left hj (hs v)⟩) ?_ hf v
    intro w
    rcases w.property.2.eq_or_lt with he|he
    · left;rw [he];exact hf
    exact .inr (hh w ⟨w.property.1,he⟩)
  have hU : ∀ v∈Y,model (push p v)∈U := fun v hv => (he ⟨v,hv⟩).1
  have hF : ContinuousOn (fun t => model (push p t)) Y := by
    intro v hv
    have hx : Index (form (code (push p v))) := (he ⟨v,hv⟩).2.1.toIndex
    exact ((model_cont hx).comp_of_eq (code_cont ha (hu.trans_le hv.1)) rfl).continuousWithinAt
  have hpath := ((convex_Icc u (1:ℝ)).isPathConnected ⟨u,le_rfl,ht⟩).image' hF
  have hjoin : JoinedIn U (model (push p 1)) (model (push p u)) := (hpath.joinedIn _ (mem_image_of_mem _ ⟨ht,le_rfl⟩) _ (mem_image_of_mem _ ⟨le_rfl,ht⟩)).mono
    (image_subset_iff.mpr hU)
  exact ⟨he ⟨u,le_rfl,ht⟩,by simpa [h₀.2.1.pos.ne'] using hjoin⟩

end Shear
end Chambers.Ascend.Basin