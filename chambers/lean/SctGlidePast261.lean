import SctGlideCross261
import SctJetPast261

/-! The strict comparison rules out a limiting
    circuit when earlier fields have outer traps. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel Chambers.Affine
variable {P E : Base} {x : Plane} {V : Plane→Plane} {K S : Set Plane}
def Keeps (P : Base) := FieldGap P ∧ Constrict.Stored P.W

theorem Cover.stored (h : Cover V S) (hg : Guard P.W K) (hL : FieldGap P) (hs : Separate P.W K)
    (hv : vertical P (V (1,0))) (hE : ∀ p∈rim K,checked P E V p) :
    ∀ᶠ q : Base×ℝ in 𝓝 (E,0),0<q.2 → ¬Keeps (P+q.2 • q.1) := by
  obtain ⟨p,hp,hz⟩:=hg.knot hs
  have hk : (1,0)∈rim K:=(SecWeak.Gap.solve hL (hg.nonzero hp.1) hz) ▸ hp
  have hx := ((h.moves hg hL hE).and (h.all_push (E:=E) hg hL hv)).and (h.intersects (E:=E) hg hk hv)
  rw [stage,nhds_prod_eq] at hx
  obtain ⟨A,ha,B,hb,hm⟩:=eventually_prod_iff.mp hx
  filter_upwards [ha] with q hq ht hh
  let Q:= P+q.2 • q.1
  have hv : ∀ᶠ u in 𝓝[>] (0:ℝ),(h.step q.2).outside Q.W P.W K u := by
    have hc : Continuous (fun u:ℝ=>u/q.2) := continuous_id.div_const _
    have hl : Tendsto (fun u:ℝ=>u/q.2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [zero_div] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin,hl.eventually hb] with u hu hv
    have he := (hm hq hv).1
    have ht' : fnew P (q,u/q.2)=bias Q.W u:=by rw [fnew,mul_div_cancel₀ _ ht.ne'];rfl
    exact ⟨ht' ▸ he.1 ht,ht' ▸ he.2 ht (div_pos hu ht) hh.1⟩
  have hS : Constrict.Stored Q.W:=hh.2
  have hl:=leading_of_good_infinity hS.inf
  have hK:=hS.trap.birth hS.rotor hl hS.sole.simple hS.sole.2.1
  obtain ⟨δ,hδ,hv⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hv
  have hδ' : ∀ᶠ d in 𝓝[>] (0:ℝ),d∈Ioo 0 (δ/2):=Ioo_mem_nhdsGT (div_pos hδ two_pos)
  obtain ⟨d,⟨hd,hdδ⟩,⟨hu,ha,hn⟩,hj,hp⟩:=(hδ'.and
    ((hS.excluded.thin hS.sole hS.inf hS.trace).and
      ((bias_limit Q.W 2).eventually (hK.and (hS.sole.near hl))))).exists
  have he (d : ℝ) (hd : 0<d) : 0<tr (bias Q.W d) 0 := by
    rw [bias_tr];exact add_pos_of_nonneg_of_pos hS.trace (mul_pos two_pos hd)
  have hd' : 0<2*d:=mul_pos two_pos hd
  have hk:=hS.rotor.biased (2*d)
  obtain ⟨H,hH,hr⟩:=(hj ⟨hk.base,he _ hd'⟩).self_of_nhds hk.base
  have h₁:=periodic_guard hk (hp hk.base).2.1 hH hr
  have h₂:=RegularRim.of_orbit hH
  obtain ⟨r,hr,hx⟩:=(hm hq (mem_of_mem_nhds hb)).2 ht hh.1 _ hd' _ h₁ h₂
  apply hn
  exact Wheel.Deform.conflicts (L:=h.step q.2) (fun _ hw=>hv ⟨hw.1,by linarith only [hw.2,hdδ]⟩) hg hd h₁ h₂ hr hx hS.rotor (he _ hd) ha hu

theorem works.stored (h : works P E V) (hg : Guard P.W K) (hL : FieldGap P) (hs : Separate P.W K) :
    ∀ᶠ q : Base×ℝ in 𝓝 (E,0),0<q.2 → ¬Keeps (P+q.2 • q.1) := by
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
  apply hu.stored hg hL hs (hv.self_of_nhds.symm ▸ h.1)
  intro x hx
  have hv:=he x (mem_insert_of_mem _ hx)
  obtain ⟨h₁,h₂⟩:=h.2.2 K hg x hx
  refine ⟨h₁.congr_of_eventuallyEq hv,?_⟩
  rw [stage_reaction,hv.self_of_nhds,hv.fderiv_eq,←stage_reaction];exact h₂

theorem works.clear (h : works P E V) (hL : FieldGap P) (hr : Constrict.Route P.W)
    {L : ℝ→Base} (h₀ : L 0=P) (h₁ : HasDerivAt L E 0) (he : ∃ᶠ t in 𝓝[>] (0:ℝ),Keeps (L t)) :
    ¬circuit P.W := by
  intro hc
  obtain ⟨K,hK,hs⟩:=hr.sole.network hr.rotor hr.inf (by rw [hr.leading];norm_num) hc
  have ht : Tendsto (fun t => (t⁻¹ • (L t-P),t)) (𝓝[>] (0:ℝ)) (𝓝 (E,0)) := by
    have hx := h₁.tendsto_slope_zero_right
    simp only [zero_add,h₀] at hx
    exact hx.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨t,hx,ht',hy⟩:=(he.and_eventually (eventually_mem_nhdsWithin.and (ht.eventually (h.stored hK hL hs)))).exists
  have hq : 0<t:=ht'
  apply hy hq
  simpa only [smul_smul,mul_inv_cancel₀ hq.ne',one_smul,add_sub_cancel] using hx
end Chambers.Sct.Cut