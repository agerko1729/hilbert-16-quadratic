import AscendEachLocate261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

theorem Strong.down (h : Strong p) (hs : Cross p m s) : deriv (D p m) s<0 := by
  obtain ⟨n,hn⟩ := h.data
  obtain ⟨u,hu,r,hr,hd⟩ := h.descends
  have he := hu.unique n hn.high hn.zero
  have he' := hu.unique m hs.pos hs.zero
  subst n
  subst m
  rw [only hn hs hr]
  exact hd.lt_of_ne (regular_cross h.live hr)

theorem Strong.sign (h : Strong p) (he : p.field.eval m=0) (hy : 0<m.2)
    (hs : s<r) (hv : Duets.Span p m s r) (ht : D p m s≤0) : D p m r<0 := by
  by_contra! hn
  obtain ⟨y,hx,hh,hd⟩ := find_cross true (f:=D p m) hs
    (fun t ht => ((hv t ht).regular he).1.sub analyticAt_id) ⟨ht,hn⟩
  exact (h.down ⟨he,hy,hv y hx,sub_eq_zero.mp hh⟩).not_ge hd

theorem unique_hot (h : Alert x p) (k : Mark p a) (ht : 0<p.R p.A)
    (hr : unitAt p (a (base p)) r) (hs : unitAt p (a (base p)) s) : r=s := by
  let w := h.close.side
  have he := heated k.toWell ((height_eq w.hp).symm.trans_gt ht)
  have ha : p.α<0 := div_neg_of_neg_of_pos (neg_neg_of_pos ht) (add_pos zero_lt_one w.pos)
  have loop {r s : ℝ} (hr : unitAt p (a (base p)) r) (hs : unitAt p (a (base p)) s) : ¬r<s := by
    intro hl
    obtain ⟨A,B,hA,h₁,h₂,hleft,hright,hret⟩ := window hs.1 he hr.1.ray.pos hl.le
    apply larger_bound w h.box.choose_spec.beta.le he ha (enclosed_good hs.1.surrounds hs.1.zero) k.upper
      (fun y hy=>hret y ⟨hA.trans_le hy.1,hy.2⟩) hleft hright
    exact .inr (.inr (.inl ⟨r,s,hl,⟨⟨⟨h₁,hl.trans h₂⟩,sub_eq_zero.mpr hr.1.fix⟩,hr.2⟩,
      ⟨⟨⟨h₁.trans hl,h₂⟩,sub_eq_zero.mpr hs.1.fix⟩,hs.2⟩⟩))
  exact le_antisymm (le_of_not_gt (loop hs hr)) (le_of_not_gt (loop hr hs))

theorem Mark.span (h : Mark p a) (hv : Duets.Span p (a (base p)) s r) :
    ∀ᶠz in 𝓝 (base p),Duets.Span (fit p z) (a z) s r := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y hy
  have hu : ContinuousAt (fun z : Base × ℝ => (z.2,z.1)) (base p,y) := by fun_prop
  exact hu.eventually (regular_ray (fit_reg p).contDiffAt.analyticAt h.smooth (hv _ hy) h.zero).2

theorem Mark.value (h : Mark p a) (hv : HasRay p.field (a (base p)) s) :
    ContinuousAt (fun z=>gapD p a (s,z)) (base p) :=
  (regular_ray (fit_reg p).contDiffAt.analyticAt h.smooth hv h.zero).1.continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)

theorem Mark.barrier (h : Mark p a) {b : ℝ} (hs : s∈Ioo r b) (hv : Duets.Span p (a (base p)) r b) :
    (D p (a (base p)) r<0 → ∀ᶠz in 𝓝 (s,base p),Strong (fit p z.2) → gapD p a z<0) ∧
    (0<D p (a (base p)) b → ∀ᶠz in 𝓝 (s,base p),Strong (fit p z.2) → 0<gapD p a z) := by
  have hk := hs.1.trans hs.2
  have htend : Tendsto Prod.snd (𝓝 (s,base p)) (𝓝 (base p)) := continuousAt_snd
  have hu : ∀ᶠ z in 𝓝 (s,base p),z.1∈Ioo r b ∧ Well (fit p z.2) (a z.2) ∧ Duets.Span (fit p z.2) (a z.2) r b :=
    (continuousAt_fst.eventually_mem (Ioo_mem_nhds hs.1 hs.2)).and (htend.eventually (h.frame.and (h.span hv)))
  constructor
  · intro ht
    have hh := (h.value (hv _ ⟨le_rfl,hk.le⟩)).eventually_mem (Iio_mem_nhds ht)
    filter_upwards [hu,htend.eventually hh] with z hz hp hw
    exact hw.sign hz.2.1.zero hz.2.1.upper hz.1.1 (fun y hy=>hz.2.2 y ⟨hy.1,hy.2.trans hz.1.2.le⟩) hp.le
  intro ht
  have hh := (h.value (hv _ ⟨hk.le,le_rfl⟩)).eventually_mem (Ioi_mem_nhds ht)
  filter_upwards [hu,htend.eventually hh] with z hz hp hw
  exact lt_of_not_ge (fun hn=>(hw.sign hz.2.1.zero hz.2.1.upper hz.1.2
    (fun y hy=>hz.2.2 y ⟨hz.1.1.le.trans hy.1,hy.2⟩) hn).not_ge hp.le)

end Chambers.Ascend.Duets.OneEach
