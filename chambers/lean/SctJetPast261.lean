import SctJetPush261
import SctAvoidMark261

/-! A strictly inward first variation excludes a
    first failure of cleanliness. The older comparison
    fields can approach along any differentiable curve. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel Chambers.Affine
variable {P E : Base} {x : Plane} {V : Plane→Plane} {K S : Set Plane}

def Holds (P : Base) := FieldGap P ∧ Hopf.Clean P.W 0 ∧ P.first<0

theorem Cover.blocks (h : Cover V S) (hg : Guard P.W K) (hL : FieldGap P) (hd : 0<P.d)
    (hv : vertical P (V (1,0))) (hE : ∀ p∈rim K,checked P E V p) :
    ∀ᶠ q : Base×ℝ in 𝓝 (E,0),0<q.2 → ¬Holds (P+q.2 • q.1) := by
  have hx := (h.moves hg hL hE).and (h.push (E:=E) hg hL hd hv)
  rw [stage,nhds_prod_eq] at hx
  obtain ⟨A,ha,B,hb,hm⟩:=eventually_prod_iff.mp hx
  filter_upwards [ha] with q hq ht hh
  let Q:= P+q.2 • q.1
  have hv : ∀ᶠ u in 𝓝[>] (0:ℝ),(h.step q.2).outside Q.W P.W K u := by
    have hc : Continuous (fun u:ℝ=>u/q.2) := continuous_id.div_const _
    have hl : Tendsto (fun u:ℝ=>u/q.2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [zero_div] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin,hl.eventually hb] with u hu hv
    have he := hm hq hv
    have ht' : fnew P (q,u/q.2)=bias Q.W u:=by rw [fnew,mul_div_cancel₀ _ ht.ne'];rfl
    exact ⟨ht' ▸ he.1 ht,ht' ▸ he.2 ht (div_pos hu ht) hh.1⟩
  exact Wheel.Deform.noGuard hv (SecWeak.Gap.sole hh.1 _) hh.2.1 (Q.value.trans_lt hh.2.2) (SecWeak.rotor ..) hg

def works (P E : Base) (V : Plane→Plane) := vertical P (V (1,0)) ∧ ContDiffAt ℝ 1 V (1,0) ∧
    ∀ K,Guard P.W K → ∀ x∈rim K,checked P E V x

theorem works.blocks (h : works P E V) (hg : Guard P.W K) (hL : FieldGap P) (hd : 0<P.d) :
    ∀ᶠ q : Base×ℝ in 𝓝 (E,0),0<q.2 → ¬Holds (P+q.2 • q.1) := by
  let T:=insert ((1,0):Plane) (rim K)
  have hT : IsCompact T := hg.compact_rim.insert _
  have hQ : 0∉T := by
    rintro (he|he)
    · simpa using congrArg Prod.fst he
    exact hg.nonzero he.1 rfl
  have hc : ∀ x∈T, ContDiffAt ℝ 1 V x := by
    rintro x (rfl|hx)
    · exact h.2.1
    exact (h.2.2 K hg x hx).1
  obtain ⟨U,S,hu,he⟩:=Cover.localize hT hQ hc
  have hv:=he (1,0) (mem_insert ..)
  apply hu.blocks hg hL hd (hv.self_of_nhds.symm ▸ h.1)
  intro x hx
  have hv:=he x (mem_insert_of_mem _ hx)
  obtain ⟨h₁,h₂⟩:=h.2.2 K hg x hx
  refine ⟨h₁.congr_of_eventuallyEq hv,?_⟩
  rw [stage_reaction,hv.self_of_nhds,hv.fderiv_eq,←stage_reaction];exact h₂

theorem works.past (h : works P E V) (hL : FieldGap P) (hd : 0<P.d)
    {L : ℝ→Base} (h₀ : L 0=P) (h₁ : HasDerivAt L E 0) (he : ∃ᶠ t in 𝓝[>] (0:ℝ),Holds (L t)) :
    ∀ K,¬Guard P.W K := by
  intro K hK
  have ht : Tendsto (fun t => (t⁻¹ • (L t-P),t)) (𝓝[>] (0:ℝ)) (𝓝 (E,0)) := by
    have hx := h₁.tendsto_slope_zero_right
    simp only [zero_add,h₀] at hx
    exact hx.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨t,hx,ht',hy⟩:=(he.and_eventually (eventually_mem_nhdsWithin.and (ht.eventually (h.blocks hK hL hd)))).exists
  have hq : 0<t:=ht'
  apply hy hq
  simpa only [smul_smul,mul_inv_cancel₀ hq.ne',one_smul,add_sub_cancel] using hx
end Chambers.Sct.Cut