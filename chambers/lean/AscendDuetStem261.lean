import AscendDuetStill261

/-! Uniform radius cuts through a limiting equilibrium or outer orbit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles Confinement One.Stable
open Bautin (model)
variable {p : Params} {m : Plane} {r R : ℝ}

def Stem (p : Params) (m : Plane) (R : ℝ) := ∀t∈Ioc 0 R,HasRay p.field m t

theorem Stem.part (h : Stem p m R) (hr : 0<r) : Span p m r R := fun _ hx => h _ ⟨hr.trans_le hx.1,hx.2⟩

theorem longer (h : Cross p m r) : ∃R,r<R ∧ Stem p m R := by
  have hu := disk_return h.periodic h.surrounds h.zero (horiz p) h.ray.pos h.launch_mem
  have ht : ∀ᶠ y in 𝓝 r, HasRay p.field m y :=
    (continuousAt_const.prodMk continuousAt_id).eventually (h.ray.family h.zero).2
  obtain ⟨a,b,hv,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  obtain ⟨R,h₁,h₂⟩ := exists_between hv.2
  refine ⟨R,h₁,fun y hy => ?_⟩
  rcases le_or_gt y r with he|he
  · exact hu y ⟨hy.1,he⟩
  exact hh ⟨hv.1.trans he,hy.2.trans_lt h₂⟩

theorem weak_uniform (h : Well p m) (ht : p.field.trace m=0) :
    ∃R,0<R ∧ ∀ᶠ w in 𝓝 (base p,m), (fit p w.1).field.eval w.2=0 → Stem (fit p w.1) w.2 R := by
  have hu := Chambers.Hopf.zeroTrace ((trace p m).symm.trans ht) ((determinant p m).symm.trans_gt h.positive)
  obtain ⟨H⟩ := hu.sectionFlow
  obtain ⟨r,hr,hh⟩ := prod_radius (FourCycles.Confinement.Hopf.hasRay H hu)
  have he : Continuous (fun w : Base × Plane => (model (fit p w.1),w.2)) := ((fit_cont p).comp continuous_fst).prodMk continuous_snd
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [(Chambers.Hopf.params.comp he).continuousAt.eventually hh] with w hw hz t ht
  simp only [Function.comp_apply,FourCycles.Flow.field_coefficients,model_field] at hw
  exact hw t (by rw [abs_of_pos ht.1];exact ht.2.trans_lt (half_lt_self hr)) hz ht.1

theorem Span.near (h : Span p m r R) (he : p.field.eval m=0) :
    (∀ t∈Icc r R,ContinuousAt (fun w : Base × Plane => D (fit p w.1) w.2 t) (base p,m)) ∧
    ∀ᶠ w in 𝓝 (base p,m), Span (fit p w.1) w.2 r R := by
  have hh := Fence.Port.uniform (w:=(model p,m)) ((evalu _ _).symm.trans he) h
  have hu : Continuous (fun w : Base × Plane => (model (fit p w.1),w.2)) := ((fit_cont p).comp continuous_fst).prodMk continuous_snd
  have hv := (hu.tendsto (base p,m)).eventually hh.2
  exact ⟨fun t ht => (hh.1 t ht).comp_of_eq hu.continuousAt rfl,hv⟩

theorem Stem.weak (s : Stem p m R) (h : Well p m) (ht : p.field.trace m=0) :
    ∀ᶠ w in 𝓝 (base p,m), (fit p w.1).field.eval w.2=0 → Stem (fit p w.1) w.2 R := by
  obtain ⟨r,hr,hh⟩ := weak_uniform h ht
  filter_upwards [hh,((s.part hr).near h.zero).2] with w hw hk hz t ht
  rcases le_total t r with hu|hu
  · exact hw hz _ ⟨ht.1,hu⟩
  exact hk _ ⟨hu,ht.2⟩

theorem Still.collar (h : Still p m) (hn : (Limits p m).Nonempty) :
    ∃R,0<R ∧ Stem p m R ∧ Free p m R ∧ D p m R≠0 := by
  obtain ⟨x,hx,hv⟩ := h.compact.exists_isGreatest hn
  obtain ⟨R,hr,hs⟩ : ∃R,x<R ∧ Stem p m R := by
    rcases hx with ⟨rfl,ht⟩|hx
    · obtain ⟨R,hr,hh⟩ := weak_uniform h.toWell ht
      exact ⟨R,hr,hh.self_of_nhds h.zero⟩
    exact longer hx
  have hp : 0<R := hx.elim (fun he => he.1 ▸ hr) (fun he => he.ray.pos.trans hr)
  have hu : Free p m R := fun t ht => (hv (.inr ht)).trans_lt hr
  exact ⟨R,hp,hs,hu,fun e => lt_irrefl _ (hu R ⟨h.zero,h.upper,hs _ ⟨hp,le_rfl⟩,sub_eq_zero.mp e⟩)⟩

end Chambers.Ascend.Duets
