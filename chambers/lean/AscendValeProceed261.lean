import AscendValeRoute261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open Bautin.Sky.Press (Gains V stroke bill inward)
variable {a : Patch → Plane} {F : Patch × ℝ → Patch} {d : Base} {J I c : ℝ}
variable {b : Bool} {f : Coeff}

def Midway (a : Patch→Plane) (F : Patch × ℝ→Patch) (v : Patch) (s I J : ℝ) :=
  ∀ t∈Ioc 0 s,Under (form (F (v,t))) (a (F (v,t))) I J

def Proceed (p : Params) (a : Patch→Plane) (F : Patch × ℝ→Patch) (c J : ℝ) :=
    ∀ᶠ z : (ℝ × Patch) × ℝ in 𝓝 ((c,code p),0),∀ u : Stack (form z.1.2) (a z.1.2),
    u.c=z.1.1 → u.c<J → J<u.r → model (form z.1.2)∈U → Area (form z.1.2) →
    (form z.1.2).field.trace (a z.1.2)<0 → 0<z.2 → ∀ I, Midway a F z.1.2 z.2 I J →
    Core (form (F (z.1.2,z.2))) (a (F (z.1.2,z.2))) J →
    tall (form (F (z.1.2,z.2))) (a (F (z.1.2,z.2))) J

theorem Outer.proceed (h : Outer p a F c J) : Proceed p a F c J := by
  filter_upwards [h] with z hz u he hl hr hu _ ht hp I hm hc
  have hh := hm _ ⟨hp,le_rfl⟩
  exact hh.make (hz u he hl hr hu ht hp hh.zero hh.sink hc)

theorem across {X : Type*} [NormedAddCommGroup X] {x : X} {P : X × ℝ→Prop}
    (h : ∀ᶠ z in 𝓝 (x,(0:ℝ)),P z) : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ∀ t∈Icc 0 z.2,P (z.1,t) := by
  obtain ⟨T,hT,hh⟩ := Motion.duration h
  filter_upwards [continuousAt_fst.eventually hh,continuousAt_snd.eventually_mem (Iio_mem_nhds hT)]
    with z hz ht t hs using hz t ⟨hs.1,hs.2.trans ht.le⟩

theorem Track.proceed (h : Track p F) (ha : Pin p m a) (hc : p.C<0) : Proceed p a F c J := by
  have ht : ∀ᶠ z in 𝓝 (code p), (form z).C<0 ∧ ContinuousAt a z :=
    (continuousAt_fst.snd.eventually_mem (Iio_mem_nhds hc)).and
      (ha.smooth.eventually_analyticAt.mono fun _ hs=>hs.continuousAt)
  rw [←h.start (code p)] at ht
  have hu := across (h.shift.and (h.cont.continuousAt.eventually ht))
  have hv : ContinuousAt (fun z : (ℝ × Patch) × ℝ => (z.1.2,z.2)) ((c,code p),0) := by fun_prop
  filter_upwards [hv.eventually hu] with z hz u _ _ hr hu ha hs hp I hi hJ
  let g := fun t=>F (z.1.2,t)
  have hg : Continuous g := h.cont.comp (continuous_const.prodMk continuous_id)
  have hm : ContinuousOn (a ∘ g) (Icc 0 z.2) :=
    fun t ht=>((hz _ ht).2.2.comp (f:=g) hg.continuousAt).continuousWithinAt
  have h₀ : tall (form (g 0)) ((a ∘ g) 0) J := by
    simp only [Function.comp_apply,g,h.start];exact ⟨hu,ha,hs,u,hr⟩
  apply continues hJ.1 hg.continuousOn hm h₀ hi _ _ ⟨hp.le,le_rfl⟩
  intro t ht ha hh hn
  have he := hi t ht
  let q := form (g t)
  obtain ⟨⟨d,hd,hs⟩,hc,_⟩ := hz t (Ioc_subset_Icc_self ht)
  have hq := ha.ne.lt_or_gt.resolve_left (fun hq=>hc.not_ge (ha.negative_C hq).le)
  obtain ⟨v⟩ := flight ha hq hc (he.simple ha) he.upper he.crowd hn
  obtain ⟨w,hw,hh',hw'⟩ := ((inward v ha hc hd).and (hs.and (Ioo_mem_nhdsLT (neg_neg_of_pos ht.1)))).exists
  have hb : t+w∈Ico 0 t := ⟨by linarith only [hw'.1],by linarith only [hw'.2]⟩
  have h₁ := hh _ hb
  have h₂ : (form (g (t+w))).q=q.q := congrArg Prod.fst hh'.1
  have h₃ : (form (g (t+w))).C=q.C := congrArg Prod.snd hh'.1
  exact no_rim h₁ (h₃.trans_lt hc) (hw _ h₁.2.1 h₂ h₃ hh'.2.1 hh'.2.2.1 hh'.2.2.2)

theorem Under.of_core (h : Area p) (he : 0<m.2) (hp : 0<p.field.det m) (ha : Pin p m a) :
    ∀ᶠ z in 𝓝 (code p),∀ I J,I∈Ioo 0 J → 0<δ (form z) (a z) I → Core (form z) (a z) J →
      (form z).field.trace (a z)<0 → side (form z) b → Under (form z) (a z) I J := by
  have hi := h.toIndex
  have hv : ContinuousAt (fun z=>Chambers.det (model (form z)) (a z)) (code p) :=
    Zeros.det_continuous.continuousAt.comp (input_reg hi ha).continuousAt
  have h₀ : 0<Chambers.det (model (form (code p))) (a (code p)) := by rwa [form_code,ha.point,←field_det,model_field]
  rw [←ha.point] at he
  filter_upwards [Index.stays (v:=code p) hi,continuousAt_snd.fst.eventually_mem (Ioi_mem_nhds h.pos),
    (params_cont (v:=code p) hi h.pos).2.1.eventually_mem (Ioi_mem_nhds (h.theta.trans h.back)),
    ha.trueAt,ha.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds he),hv.eventually_mem (Ioi_mem_nhds h₀)]
    with z hi hA hb he hm hp I J hI hu hc hs hv
  refine ⟨hi,hA,hb.le,he,hm,hs,?_,⟨b,hv⟩,hI.2,fun s ht=>hc.2.1 s ⟨hI.1.trans_le ht.1,ht.2⟩,hu,hc.2.2⟩
  change 0<Chambers.det (model (form z)) (a z) at hp
  rwa [←field_det,model_field] at hp

end Chambers.Ascend.Basin.Vale
