import AscendBasinWind261

/-! At a strong limiting mark, a regular middle root and
an exterior negative test force uniformly lower damping.
No upper limit of the outer radius is used. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Shear
open FourCycles Confinement One.Stable
open Bautin (model)
variable {p : Params} {m : Plane} {x L J : ℝ}
variable {X : Type*} {l : Filter X} {q : X → Params} {a : X → Plane}

theorem lower_e (h : Area p) (hc : 0≤p.C) {s : ℝ} (hs : 0<s) (ht : s≤1) : p.e≤(push p s).e := by
  have ha : 1<p.A := by linarith only [h.large]
  have he : p.e≤0 := by linarith only [h.force_end,mul_nonneg hc h.pos.le]
  have hN : s≤N p s := by
    have hz := E_ge ha hs ht
    unfold ε at hz
    simpa only [one_mul] using (le_div_iff₀ hs).mp (sub_nonneg.mp hz)
  have hratio : s^2/N p s≤1 := (div_le_one (N_pos ha hs)).mpr ((by
    linarith only [mul_le_mul_of_nonneg_left ht hs.le] : s^2≤s).trans hN)
  simpa [push] using mul_le_mul_of_nonpos_right hratio he

theorem reaches (hp : Area p) (hc : Cross p m x) (hl : L<x) (hj : x<J)
    (hd : ∀ y∈Icc L J,HasRay p.field m y) (hj' : δ p m J<0)
    (hq : Tendsto (fun i => code (q i)) l (𝓝 (code p))) (ha : Tendsto a l (𝓝 m))
    (t : ∀ i,Stack (q i) (a i)) (hr : Tendsto (fun i => (t i).c) l (𝓝 x))
    (hreg : ∀ᶠ i in l,model (q i)∈U ∧ Area (q i) ∧ (q i).field.trace (a i)<0 ∧ 0≤(q i).C) :
    ∃ u∈Ioo 0 1, ∀ᶠ i in l, ∀ s∈Icc u 1,
      (∀ v∈Icc s 1,(push (q i) v).field.trace (send (q i) v (a i))<0) →
      tall (push (q i) s) (send (q i) s (a i)) (s*J) ∧ JoinedIn U (model (q i)) (model (push (q i) s)) := by
  have hf : Tendsto (fun i => (model (q i),a i)) l (𝓝 (model p,m)) :=
    ((model_cont (v:=code p) hp.toIndex).tendsto.comp hq).prodMk_nhds ha
  have hJ := hd J ⟨(hl.trans hj).le,le_rfl⟩
  have hD := (relay hf hc.zero hJ tendsto_const_nhds).1.eventually (Iio_mem_nhds hj')
  have hT : ∀ᶠ i in l,tall (q i) (a i) J ∧ (t i).c<J ∧ 0≤(q i).C := by
    filter_upwards [hD,hr.eventually (Ioo_mem_nhds hl hj),hold_band hf hc.zero hd,hreg]
      with i hd hr hh hv
    obtain ⟨hu,hA,ht,hC⟩ := hv
    refine ⟨⟨hu,hA,ht,t i,lt_of_not_ge ?_⟩,hr.2,hC⟩
    intro hn
    rcases hn.eq_or_lt with he|he
    · change δ (q i) (a i) J<0 at hd
      rw [←he,show δ (q i) (a i) (t i).r=0 from sub_eq_zero.mpr (t i).high.fix] at hd
      exact hd.false
    exact (outside (t i) hu ht he (fun x hx => hh _ ⟨(hr.1.trans (t i).cr).le.trans hx.1,hx.2⟩)).not_gt hd
  have hg := uniform (X:=X×ℝ) (l:=l×ˢ𝓝 (1:ℝ)) (q:=q ∘ Prod.fst) (a:=a ∘ Prod.fst)
    (r:=fun z => (t z.1).c) hp hc hj hJ hj' (hq.comp tendsto_fst) (ha.comp tendsto_fst)
    (hr.comp tendsto_fst) tendsto_snd
  obtain ⟨B,hB,V,hV,hh⟩ := eventually_prod_iff.mp hg
  obtain ⟨b,c,hbc,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt zero_lt_one hbc.1)
  have hpos := (le_max_left _ _).trans_lt hu
  have hl := (le_max_right _ _).trans_lt hu
  refine ⟨u,⟨hpos,hu'⟩,?_⟩
  filter_upwards [hT,hB] with i ht hi s hs he
  apply sweep (t i).mid.ray.pos ht.2.1 ht.1 (hpos.trans_le hs.1) hs.2
  intro v hv
  exact hh hi (hsub ⟨hl.trans_le (hs.1.trans hv.1),hv.2.trans hbc.2⟩) hv.2 ht.2.2 ht.1
    (sub_eq_zero.mpr (t i).mid.fix) (he v ⟨hv.1,hv.2.le⟩)

end Chambers.Ascend.Basin.Shear