import AscendDuetPass261

/-! At any cleared dual septic, every sufficiently small
    positive pulse has the same chamber. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Bautin (model)
open Shelf (Site)
variable {p : Params} {v : Site} {x y : U}

theorem tip_zero (ha : Place p (endA p)) : Shelf.grade (param (tip p))=0 := by
  rw [tip,ridge_grade ha,mul_zero]
theorem tip_five (hp : LargerSide p) : Focused.strength (param (tip p))=5 := by
  have := hp.left
  change (1+2*p.q)*(1+endA p)=5
  unfold endA;field_simp;ring

theorem septic_near (h : Flat (param v)) (hc : Carry (param v))
    (h₀ : Shelf.grade (param v)=0) (h₅ : Focused.strength (param v)=5) :
    ∀ᶠw in 𝓝 v,w.2.2.2=0 → Rising (param w) → Ready (param w) := by
  open FourCycles.Focus.General in
  let p := param v
  let ht := FlatSheet.focus_trace h.focus
  have hz := (Shelf.grade_zero h.focus).mp h₀
  have hd : D4 (mode (field (model p)) (vertex p))=0 := by simpa [Hopf.first] using hz
  obtain ⟨ha,hs⟩ := h.focus.third hz h₅
  have := ht.wpos
  let P := order ht (F8 _ hd ha) hs.ne
  have hP : P.c<0 := mul_neg_of_pos_of_neg (by positivity) hs
  obtain ⟨H⟩ := ht.sectionFlow
  obtain ⟨R,hR,hg⟩ := FourCycles.Confinement.prod_radius (FourCycles.Confinement.Hopf.hasRay H ht)
  obtain ⟨r,hr,h₁⟩ := Hopf.stable_test P ht (mul_pos_of_neg_of_neg hP (show (-1:ℝ)<0 by norm_num)) hR
  let a := fun w => (model (param w),vertex (param w))
  have ha : Tendsto a (𝓝 v) (𝓝 (model p,vertex p)) :=
    ((Shelf.works h.left).prodMk (Shelf.vertex_good h.left).continuousAt).tendsto
  obtain ⟨b,hb⟩ := h.bank hc
  filter_upwards [ha.eventually h₁,((Hopf.params.tendsto _).comp ha).eventually hg,hb.near hc] with w hv hh hw he hn
  obtain ⟨t,m,hm,hc⟩ := hw he.le
  have hu := (height_eq hm.region.hp).trans ((Shelf.height_form w).trans he)
  obtain ⟨rfl,hf⟩ := hm.focus hu
  have hv := hv ((evalu _ _).symm.trans hm.zero)
  simp only [Function.comp_apply,a,FourCycles.Flow.field_coefficients,model_field] at hh
  refine ⟨⟨_,hm⟩,hf,hc,r,?_,?_,hn _ hr.1⟩
  · exact fun y hy => hh y (by rw [abs_of_pos hy.1];exact hy.2.trans_lt hr.2) hm.zero hy.1
  simpa [a,Hopf.displacement,model_field] using hv

theorem Ready.exists (h : Ready (param v)) : ∃x,Contact x v := by
  obtain ⟨R,hR,hc⟩ := Metric.mem_nhds_iff.mp h.opened
  let S := Metric.ball v R ∩ lowered
  have hs (u : Site) (hu : u∈S) := (hc hu.1).2 hu.2
  obtain ⟨t,ht,hb⟩ := (((lowering (Shelf.grounded h.focus)).eventually (Metric.ball_mem_nhds _ hR)).and
    eventually_mem_nhdsWithin).exists
  have h₁ : Shelf.move v t∈S := ⟨ht,hb⟩
  let F := fun w => model (param w)
  have hf : ContinuousOn F S := fun u hu => (Shelf.works (hs u hu).region.left).continuousWithinAt
  have hg := (((convex_ball v R).inter lowered_convex).isPathConnected ⟨_,h₁⟩).image' hf
  have hP : F '' S⊆U := image_subset_iff.mpr fun w hw => (hs w hw).live
  refine ⟨⟨_,(hs _ h₁).live⟩,reach_of_near (Shelf.grounded h.focus) ?_,h⟩
  filter_upwards [Metric.ball_mem_nhds _ hR] with w hw h₂
  have hw : w∈S := ⟨hw,h₂⟩
  exact ⟨hs w hw,(hg.joinedIn _ (mem_image_of_mem _ h₁) _ (mem_image_of_mem _ hw)).mono hP⟩

theorem Tipped.occupied (h : Tipped x p) (hp : LargerSide p) (ha : Place p (endA p)) :
    Carry (param (tip p)) := (trim hp ha h.choose_spec.1 h.choose_spec.2).1

theorem Tipped.born (h : Carry (param (tip p))) (hp : LargerSide p) (ha : Place p (endA p)) :
    ∃x,Tipped x p := by
  let f := ridge p (endA p)
  have hf : Continuous f := by unfold f ridge;fun_prop
  let h₀ := (ridge_zone hp ha (b:=0) le_rfl).flat
  have hs := septic_near h₀ h (tip_zero ha) (tip_five hp)
  obtain ⟨d,hd,hg⟩ := (eventually_mem_nhdsWithin.and
    ((hf.tendsto 0).eventually hs |>.filter_mono (show 𝓝[>] (0:ℝ)≤𝓝 _ from nhdsWithin_le_nhds))).exists
  have he : 0<Shelf.grade (param (ridge p (endA p) d)) := by rw [ridge_grade ha];exact mul_pos (sub_pos.mpr ha.lower) hd
  obtain ⟨x,hx⟩ := (hg rfl (rising (ridge_zone hp ha hd.le).flat.focus (.inl he))).exists
  exact ⟨x,d,hd,hx⟩

theorem Tipped.same (hx : Tipped x p) (hy : Tipped y p) (hp : LargerSide p) (ha : Place p (endA p)) :
    JoinedIn U x.val y.val := by
  obtain ⟨a,ha',hu⟩ := hx
  obtain ⟨b,hb,hv⟩ := hy
  have hd := lt_min ha' hb
  have h₁ := (trim hp ha ha' hu).2 _ ⟨hd,min_le_left _ _⟩
  have h₂ := (trim hp ha hb hv).2 _ ⟨hd,min_le_right _ _⟩
  exact h₁.same h₂.1

end Chambers.Ascend.Duets
