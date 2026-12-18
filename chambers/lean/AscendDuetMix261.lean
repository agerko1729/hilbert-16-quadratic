import AscendDuetStrips261
import AscendDuetCharge261

/-! Incidence of the two detunings at an ordinary weak pair. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Bautin (model)
open Shelf (Site)
variable {v : Site} {x y : U}

theorem Contact.negative (h : Contact x v) (hn : ¬Reached x) : Shelf.grade (param v)<0 := by
  by_contra! hs
  rcases hs.eq_or_lt with he|he
  swap;exact hn (h.tip he)
  let p := param v
  let w := h.2.zone ((Shelf.grade_eq h.2.focus).symm.trans_ge hs)
  rw [grade_pad w.left_end] at he
  have he' : crest p p.A-p.e=0 := (mul_eq_zero.mp he.symm).resolve_left (sub_pos.mpr w.left_end).ne'
  have hz : ridge p p.A 0=v := by
    unfold ridge
    rw [sub_zero,sub_eq_zero.mp he',←Shelf.grounded h.2.focus]
    rfl
  have hf : Continuous (ridge p p.A) := by unfold ridge;fun_prop
  have ht := (hf.tendsto 0).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  rw [hz] at ht
  obtain ⟨b,hb,hc⟩ := (eventually_mem_nhdsWithin.and (ht.eventually h.persists)).exists
  apply hn ((hc rfl).tip ?_)
  rw [ridge_grade w.place]
  exact mul_pos (sub_pos.mpr w.left_end) hb

theorem Contact.pair (h : Contact x v) (hn : ¬Reached x) : TwinTest (param v) := by
  have hf := h.2.focus
  obtain ⟨b,hb⟩ := h.2.bed
  have hh := (Shelf.grade_neg hf).mp (h.negative hn)
  obtain ⟨R,hs,hd,X,hX,hp⟩ := h.2.pulse
  obtain ⟨L,hL,hl⟩ := negative_test ((evalu _ _).symm.trans hf.zero) ((trace _ _).symm.trans hf.weak)
    ((determinant _ _).symm.trans_gt hf.positive) hh hX.1
  exact ⟨hb.region,hf,hb.pure,hb.safe h.2.carry,hh,L,X,R,
    ⟨hf.zero,hb.upper,hL.2,fun y hy=>hs y ⟨hL.1.trans_le hy.1,hy.2.trans hX.2.le⟩,hl,hp⟩,
    hX.2,hs.part hX.1,hp,hd⟩

def Mix (x y : U) (v : Site) := Contact x v ∧ Shelf.GoodPair y v

theorem Contact.mixed (h : Contact x v) (hn : ¬Reached x) : ∃ y,Mix x y v := by
  have hw := h.pair hn
  obtain ⟨R,hR,hc⟩ := Metric.mem_nhds_iff.mp (Shelf.collar hw)
  let S := Metric.ball v R ∩ Shelf.elevated
  have hs (u : Site) (hu : u∈S) := (hc hu.1).2 hu.2
  obtain ⟨t,ht,hb⟩ := (((Shelf.rising (Shelf.grounded hw.focus)).eventually (Metric.ball_mem_nhds _ hR)).and
    eventually_mem_nhdsWithin).exists
  have h₁ : Shelf.move v t∈S := ⟨ht,hb⟩
  let F := fun w => model (param w)
  have hf : ContinuousOn F S := fun u hu => (Shelf.works (hs u hu).1.left).continuousWithinAt
  have hg := (((convex_ball v R).inter Shelf.raised_convex).isPathConnected ⟨_,h₁⟩).image' hf
  have hP : F '' S⊆U := image_subset_iff.mpr fun w hw => (hs w hw).2.2.1
  have he (w : Site) (hu : w∈S) : JoinedIn U (reflect (F (Shelf.move v t))) (reflect (F w)) :=
    reflected_path _ ((hg.joinedIn _ (mem_image_of_mem _ h₁) _ (mem_image_of_mem _ hu)).mono hP)
  refine ⟨⟨_,(he _ h₁).target_mem⟩,h,Shelf.reach_of_near (Shelf.grounded hw.focus) ?_,hw⟩
  filter_upwards [Metric.ball_mem_nhds _ hR] with w hw h₂
  exact ⟨hs w ⟨hw,h₂⟩,he w ⟨hw,h₂⟩⟩

theorem Mix.near (h : Mix x y v) : ∀ᶠw in 𝓝 v,w.2.2.2=0 → Mix x y w := by
  filter_upwards [h.1.persists,h.2.persists] with w hw hk he
  exact ⟨hw he,hk he⟩

theorem Mix.keeps {g : ℝ → Site} {s T : ℝ} (h : Mix x y (g s)) (hn : ¬Reached x)
    (hc : ∀t∈Icc s T,ContinuousAt g t) (hu : ∀t∈Icc s T,Contact x (g t)) :
    ∀t∈Icc s T,Mix x y (g t) := by
  apply forever (Q:=fun t=>Mix x y (g t)) h
  · intro t ht hv
    filter_upwards [(hc _ ht).eventually hv.near] with u hw ht
    exact hw (Shelf.grounded (hu _ ht).2.focus)
  intro t ht hg
  have hh := (hc _ (Ioc_subset_Icc_self ht)).tendsto.mono_left (show 𝓝[<] t≤𝓝 t from nhdsWithin_le_nhds)
  have he := hu _ (Ioc_subset_Icc_self ht)
  refine ⟨he,isClosed_closure.mem_of_tendsto hh ?_,he.pair hn⟩
  filter_upwards [Ioo_mem_nhdsLT ht.1] with u hu
  exact (hg _ (Ioo_subset_Ico_self hu)).2.1

end Chambers.Ascend.Duets