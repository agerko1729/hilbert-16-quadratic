import AscendValeSail261
import AscendValeCurve261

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

open FourCycles Confinement
open Shelf (grade)
variable {L J R : ℝ} {a : Patch → Plane}

structure Posts (p : Params) (m : Plane) (L J R : ℝ) : Prop where
  between : J∈Ioo L R
  span : ∀ t∈Icc L R,HasRay p.field m t
  low : 0<δ p m L
  high : 0<δ p m R

def Breach (p : Params) (m : Plane) := ∃ L J R,Posts p m L J R ∧ δ p m J<0

theorem up_test (h : Mark p) (hg : 0<grade p) (hs : 0<s) :
    ∃ L∈Ioo 0 s,0<δ p (vertex p) L :=
  positive_test ((evalu _ _).symm.trans h.zero) ((trace _ _).symm.trans h.weak)
    (by rw [←field_det,model_field];exact h.positive) ((grade_pos h).mp hg) hs

theorem cover_fold (h : Mark p) (hg : 0<grade p) (c : Cross p (vertex p) r)
    (hz : deriv (δ p (vertex p)) r=0) : ∃ L R,Posts p (vertex p) L r R := by
  obtain ⟨L,hL,hl⟩ := up_test h hg c.ray.pos
  obtain ⟨R,hR,hr,ht⟩ := lift_right h hg c hz ⟨hL.1,hL.2.le⟩ hl.ne'
  exact ⟨L,R,⟨hL.2,hR⟩,ht,hl,hr⟩

def echo (a : Patch → Plane) (w : ℝ × Patch) := δ (form w.2) (a w.2) w.1

theorem echoes (hi : Index p) (h : Pin p m a) (he : p.field.eval m=0) (hr : HasRay p.field m r) :
    AnalyticAt ℝ (echo a) (r,code p) ∧
    ∀ᶠ w in 𝓝 (r,code p),HasRay (form w.2).field (a w.2) w.1 := by
  let u := fun w : ℝ × Patch => ((model (form w.2),a w.2),w.1)
  have hh : AnalyticAt ℝ (fun w : ℝ × Patch => w.2) (r,code p) := analyticAt_snd
  have hs : AnalyticAt ℝ u (r,code p) :=
    (((model_reg (v:=code p) hi).comp_of_eq hh rfl).prod (h.smooth.comp_of_eq hh rfl)).prod analyticAt_fst
  have hw : u (r,code p)=((model p,m),r) := by simp [u,h.point]
  obtain ⟨ha,hb⟩ := road he hr
  rw [←hw] at ha hb
  have H : passage ∘ u=echo a := by funext w;simp only [Function.comp_apply,passage,u,model_field,echo,δ]
  exact ⟨H ▸ ha.comp hs,by simpa only [u,model_field] using hs.continuousAt.eventually hb⟩

theorem echo_cont (hi : Index p) (h : Pin p m a) (he : p.field.eval m=0) (hr : HasRay p.field m r) :
    ContinuousAt (fun w=>δ (form w) (a w) r) (code p) :=
  (echoes hi h he hr).1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

theorem Posts.stay (w : Posts p m L J R) (hi : Index p) (h : Pin p m a) (he : p.field.eval m=0) :
    ∀ᶠ z in 𝓝 (code p),Posts (form z) (a z) L J R := by
  have hv := (w.between.1.trans w.between.2).le
  have ht : ∀ᶠ z in 𝓝 (code p),∀ s∈Icc L R,HasRay (form z).field (a z) s := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hu : ContinuousAt (fun t : Patch × ℝ => (t.2,t.1)) (code p,s) := by fun_prop
    exact hu.eventually (echoes hi h he (w.span s hs)).2
  have hg (s : ℝ) (hs : s∈Icc L R) (hd : 0<δ p m s) :
      ∀ᶠ z in 𝓝 (code p),0<δ (form z) (a z) s := by
    rw [←h.point] at hd
    exact (echo_cont hi h he (w.span s hs)).eventually_mem (Ioi_mem_nhds hd)
  filter_upwards [ht,hg L ⟨le_rfl,hv⟩ w.low,hg R ⟨hv,le_rfl⟩ w.high] with z ht hl hr
  exact ⟨w.between,ht,hl,hr⟩

theorem Breach.stay (w : Breach p m) (hi : Index p) (h : Pin p m a) (he : p.field.eval m=0) :
    ∀ᶠ z in 𝓝 (code p),Breach (form z) (a z) := by
  obtain ⟨L,J,R,hp,hj⟩ := w
  have ht := echo_cont hi h he (hp.span J (Ioo_subset_Icc_self hp.between))
  rw [←h.point] at hj
  filter_upwards [hp.stay hi h he, ht.eventually_mem (Iio_mem_nhds hj)] with z hz ht
  exact ⟨L,J,R,hz,ht⟩

end Chambers.Ascend.Basin.Vale
