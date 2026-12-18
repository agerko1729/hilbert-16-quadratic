import AscendBasinOccurrence261

/-! Every triple chamber in the positive-index
indefinite chart reaches a weak mark. No assumptions
are made on finite collisions or polycycles of the limit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles (Params)
open Bautin (model)
open Peak (tail tail_le)
variable {p : Params} {m : Plane}

theorem Shear.strong {X : Type*} {l : Filter X} {q : X → Params} {a : X → Plane}
    (hp : Area p) (ht : p.field.trace m<0)
    (hq : Tendsto (fun i => code (q i)) l (𝓝 (code p))) (ha : Tendsto a l (𝓝 m))
    {v : ℝ} (hv : v∈Ioo 0 1) :
    ∃ u∈Ioo v 1, ∀ᶠ i in l, (push (q i) u).A<p.A ∧
      ∀ s∈Icc u 1, (push (q i) s).field.trace (send (q i) s (a i))<0 := by
  let z : Patch × Plane := (code p,m)
  let f := fun w : (Patch × Plane) × ℝ =>
    (form w.1.1).field.trace w.1.2+ε (form w.1.1) w.2*w.1.2.2
  have h₀ : f (z,1)=p.field.trace m := by simp [f,z,ε,N,A,hp.pos.ne']
  have h₁ : 1<p.A := by linarith only [hp.large]
  have hh : ContinuousAt f (z,1) := by
    have hm : (z,(1:ℝ)).2*(z,(1:ℝ)).1.1.2.1≠0 := by simpa [z,code,base] using hp.pos.ne'
    simp only [f,ε,N,A,form,Params.field,FourCycles.Field.trace,FourCycles.Poly.dx,FourCycles.Poly.dy]
    fun_prop (disch := first | exact hm | exact one_ne_zero)
  obtain ⟨B,hB,S,hS,hh'⟩ := mem_nhds_prod_iff.mp (hh.eventually_mem (Iio_mem_nhds (h₀.trans_lt ht)))
  obtain ⟨b,c,hbc,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hS
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt hv.2 hbc.1)
  have hl := (le_max_left _ _).trans_lt hu
  have hr := (le_max_right _ _).trans_lt hu
  have hd : A p u<p.A := by unfold A;linarith only [mul_lt_mul_of_pos_right hu' (sub_pos.mpr h₁)]
  have he := ((hq.snd_nhds.fst_nhds.sub_const 1).const_mul u).const_add 1
  refine ⟨u,⟨hl,hu'⟩,?_⟩
  filter_upwards [(hq.prodMk_nhds ha).eventually hB,hq.snd_nhds.fst_nhds.eventually (Ioi_mem_nhds h₁),
    he.eventually (Iio_mem_nhds hd)] with i hi hA hlt
  refine ⟨hlt,fun s hs => ?_⟩
  have hpos := (hv.1.trans hl).trans_le hs.1
  rw [(image_data hA hpos (a i)).2]
  exact mul_neg_of_pos_of_neg hpos (hh' (show ((code (q i),a i),s)∈B×ˢS from
    ⟨hi,hsub ⟨hr.trans_le hs.1,hs.2.trans_lt hbc.2⟩⟩))

theorem Occurrence.weak (h : Occurrence p) (hq : 0<p.q) (hc : 0<p.C) :
    h.chart.field.trace h.src=0 := by
  by_contra hn
  have ht := h.toParcel.tr_le.lt_of_ne hn
  have hidx : h.chart.q=p.q := h.inside.1.1
  obtain ⟨φ,hφ,c,hr,hc'⟩ := h.toParcel.mid_tight (hidx.symm ▸ hq)
  have hx := hr.resolve_left (fun he => hn he.2)
  obtain ⟨L,J,hL,hl,hJ,_,hD,hret⟩ := sink_window hx ht hx.ray.pos le_rfl
  have hd : ∀ r∈Icc L J,FourCycles.Confinement.HasRay h.chart.field h.src r :=
    fun _ hu => hret _ ⟨hL.trans_le hu.1,hu.2⟩
  have hs := (h.stopped hφ hc').resolve_left (fun he => hn ((trace _ _).trans he))
  rw [model_field] at hs
  have hneg : δ h.chart h.src J<0 := (hs L J hl hJ hd).lt_of_ne hD
  let q := h.v ∘ φ
  let a := h.a ∘ φ
  let t := fun n => h.nests (φ n)
  have hlq : Tendsto (fun i => code (q i)) tail (𝓝 (code h.chart)) :=
    (h.fields.comp hφ.tendsto_atTop).mono_left tail_le
  have hla : Tendsto a tail (𝓝 h.src) := (h.marks.comp hφ.tendsto_atTop).mono_left tail_le
  obtain ⟨u,hu,hu'⟩ := Shear.reaches h.range hx hl hJ hd hneg hlq hla t hc'
    (Eventually.of_forall fun n => ⟨h.members (φ n),(h.present (φ n)).won.2.1,h.sink (φ n),(h.present (φ n)).force hc |>.le⟩)
  obtain ⟨v,hv,hv'⟩ := Shear.strong h.range ht hlq hla hu
  obtain ⟨n,hn,h₁,h₂⟩ := (hu'.and hv').exists
  obtain ⟨hw,hj⟩ := hn v ⟨hv.1.le,hv.2.le⟩ h₂
  exact h₁.not_ge (h.minimum _ ((h.present (φ n)).shear hc (hu.1.trans hv.1) hv.2.le hw.win hj))

theorem indefinite_weak (h : Win p) (hq : 0<p.q) (hc : 0<p.C) :
    ∃ t : Occurrence p,Mark t.chart ∧ t.src=vertex t.chart := by
  obtain ⟨t⟩ := occurrence h hq hc
  obtain ⟨hs,hm⟩ := t.range.at_vertex t.toParcel.zero t.toParcel.upper (t.weak hq hc)
  exact ⟨t,hm,hs⟩

end Chambers.Ascend.Basin