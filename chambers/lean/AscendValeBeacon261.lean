import AscendValeLever261
import AscendValeInitial261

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

theorem Under.core (h : Under p m I J) : Core p m J := by
  obtain ⟨u,hu,hc⟩ := h.mid
  refine ⟨h.left.trans h.ij,?_,h.down⟩
  intro r hr
  rcases le_total r I with he|he
  · exact FourCycles.Confinement.disk_return hc.periodic hc.surrounds hc.zero
      (FourCycles.Confinement.horiz p) hc.ray.pos hc.launch_mem r ⟨hr.1,he.trans hu.1.le⟩
  exact h.span _ ⟨he,hr.2⟩

theorem build (h : Area p) (he : 0<m.2) (hp : 0<p.field.det m) (ha : Pin p m a)
    (ht : p.field.trace m<0) (hz : p.field.eval m=0)
    (hL : 0<r) (hJ : Core p m J) (hl : r<J) :
    ∀ᶠ z in 𝓝 (code p),∀ I∈Ico r J,0<δ (form z) (a z) I → side (form z) b → Under (form z) (a z) I J := by
  have hi := h.toIndex
  have hv : ContinuousAt (fun z=>det (model (form z)) (a z)) (code p) :=
    Zeros.det_continuous.continuousAt.comp (input_reg hi ha).continuousAt
  have htr : ContinuousAt (fun z=>tr (model (form z)) (a z)) (code p) :=
    Zeros.tr_continuous.continuousAt.comp (input_reg hi ha).continuousAt
  have h₀ : 0<det (model (form (code p))) (a (code p)) := by rwa [form_code,ha.point,←field_det,model_field]
  have h₁ : tr (model (form (code p))) (a (code p))<0 := by rwa [form_code,ha.point,←trace]
  have h₂ : δ (form (code p)) (a (code p)) J<0 := by simpa [ha.point] using hJ.2.2
  have hw : ∀ᶠ z in 𝓝 (code p),∀ s∈Icc r J,HasRay (form z).field (a z) s := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hu : ContinuousAt (fun t : Patch × ℝ => (t.2,t.1)) (code p,s) := by fun_prop
    exact hu.eventually (echoes hi ha hz (hJ.2.1 _ ⟨hL.trans_le hs.1,hs.2⟩)).2
  have hc := (echo_cont hi ha hz (hJ.2.1 _ ⟨hJ.1,le_rfl⟩)).eventually_mem (Iio_mem_nhds h₂)
  rw [←ha.point] at he
  filter_upwards [Index.stays (v:=code p) hi,continuousAt_snd.fst.eventually_mem (Ioi_mem_nhds h.pos),
    (params_cont (v:=code p) hi h.pos).2.1.eventually_mem (Ioi_mem_nhds (h.theta.trans h.back)),
    ha.trueAt,ha.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds he),hv.eventually_mem (Ioi_mem_nhds h₀),
    htr.eventually_mem (Iio_mem_nhds h₁),hc,hw]
    with z hi hA hb he hm hp hs hj hr I hI hu hv
  refine ⟨hi,hA,hb.le,he,hm,(trace ..).trans_lt hs,?_,⟨b,hv⟩,hI.2,fun s ht=>hr s ⟨hI.1.trans ht.1,ht.2⟩,hu,hj⟩
  change 0<det (model (form z)) (a z) at hp
  rwa [←field_det,model_field] at hp

def Beacon (p : Params) (a : Patch→Plane) (d : Base) (c J : ℝ) :=
  ∃ L,0<L ∧ L<J ∧ ∃ I : ℝ→ℝ, ∀ᶠ z : (ℝ × Patch) × ℝ in 𝓝 ((c,code p),0),
    0<z.2 → echo a z.1=0 → I z.1.1∈Ico L J ∧ 0<echo a (I z.1.1,straight d (z.1.2,z.2))

theorem beacon (h : Area p) (ha : Pin p m a) (hc : Cross p m c) (hJ : Down p m c J)
    (he : deriv (δ p m) c≤0) (hd : deriv (δ p m) c=0 →0<lever p a c d) : Beacon p a d c J := by
  rcases he.eq_or_lt with he|he
  · refine ⟨c/2,half_pos hc.ray.pos,(half_lt_self hc.ray.pos).trans hJ.1,id,?_⟩
    filter_upwards [echo_gain h ha hc (hd he),
      continuousAt_fst.fst.eventually_mem (Ioo_mem_nhds (half_lt_self hc.ray.pos) hJ.1)] with z hz hl ht hr
    exact ⟨Ioo_subset_Ico_self hl,hr ▸ hz ht⟩
  have h₀ : δ p m c=0 := sub_eq_zero.mpr hc.fix
  have hp : ∀ᶠ t in 𝓝[<] c,0<δ p m t := by
    filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_neg he h₀).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hf
    exact sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hf)))
  obtain ⟨L,hL,hv⟩ := ((show ∀ᶠt in 𝓝[<] c,t∈Ioo 0 c from Ioo_mem_nhdsLT hc.ray.pos).and hp).exists
  have hl := hL.2.trans hJ.1
  refine ⟨L,hL.1,hl,fun _=>L,?_⟩
  rw [←ha.point] at hv
  have ht := (echo_cont h.toIndex ha hc.zero (hJ.2.1.2.1 L ⟨hL.1,hl.le⟩)).eventually_mem (Ioi_mem_nhds hv)
  rw [←straight_start d (code p)] at ht
  have hk : ContinuousAt (fun z : (ℝ × Patch) × ℝ => (z.1.2,z.2)) ((c,code p),0) := by fun_prop
  filter_upwards [hk.eventually ((straight_reg d _).continuousAt.eventually ht)] with z hz _ _
  exact ⟨⟨le_rfl,hl⟩,hz⟩

end Chambers.Ascend.Basin.Vale
