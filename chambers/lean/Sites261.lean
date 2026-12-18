import PairedReturn261
import RootExtract261
import RootGerm261
import Split261

/-! The simultaneous equations for periodic images at a moving
marked root of an unrestricted quadratic vector field. -/
open Function Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hopf
open FourCycles.Confinement (Signed ZeroTrace origin)
open FourCycles.Confinement.Hopf (Half)
open RootsChart
variable {f : Coeff} {p : Plane} {m : ℕ} {H : Signed (field f) p}

def centerAt (f : Coeff) (p : Plane) : Coeff :=
  ![f 0-(vel f p).1,f 1,f 2,f 3,f 4,f 5,f 6-(vel f p).2,f 7,f 8,f 9,f 10,f 11]

def guide (w : Mark) : Mark := (centerAt w.1 w.2,w.2)

theorem guide_zero (w : Mark) : vel (guide w).1 (guide w).2 = 0 := by
  ext <;> simp [guide,centerAt,vel,hom] <;> ring

theorem guide_self {w : Mark} (h : vel w.1 w.2=0) : guide w = w := by
  refine Prod.ext ?_ rfl
  ext i
  fin_cases i <;> simp [guide,centerAt,h]

theorem guide_smooth : ContDiff ℝ ω guide := by
  refine ContDiff.prodMk ?_ contDiff_snd
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [centerAt,vel,hom] <;> fun_prop

def data (w : Mark) := (FourCycles.Flow.coefficients (field w.1),w.2)

theorem data_smooth : ContDiff ℝ ω data := by
  refine ContDiff.prodMk ?_ contDiff_snd
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [field,FourCycles.Flow.coefficients] <;> fun_prop

abbrev Charts (m : ℕ) := Mark × Sites m

def site (m i : ℕ) (w : Charts m) := if hi : i < m then w.2 ⟨i,hi⟩ else 0
def partner (B : Half H) (m i : ℕ) (w : Charts m) :=
  B.partner (data (guide w.1),site m i w)
def front (H : Signed (field f) p) (m : ℕ) (w : Charts m × ℝ) :=
  Signed.gap H (data (guide w.1.1),w.2)
def chart (B : Half H) (m : ℕ) := equations m (front H m) (site m) (partner B m)

theorem site_smooth (m i : ℕ) : ContDiff ℝ ω (site m i) := by
  unfold site; split <;> fun_prop

@[simp] theorem site_nil (m i : ℕ) (w : Mark) : site m i (w,0) = 0 := by simp [site]

@[simp] theorem partner_nil (B : Half H) (m i : ℕ) (w : Mark) : partner B m i (w,0) = 0 := by
  simp [partner,FourCycles.Confinement.Hopf.Half.partner]

theorem chain (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0) (m : ℕ) :
    Chain m (front H m) (site m) (partner B m) ((f,p),0) := by
  have eq : guide (f,p)=(f,p) := guide_self he
  have hm : ContDiff ℝ ω (fun w : Charts m => data (guide w.1)) :=
    data_smooth.comp (guide_smooth.comp contDiff_fst)
  refine ⟨?_,fun i _ n => ((site_smooth m i).of_le le_top).contDiffAt,?_,
    fun i _ => site_nil _ _ _,fun i _ => partner_nil _ _ _ _⟩
  · let g := fun w : Charts m × ℝ => (data (guide w.1.1),w.2)
    have hg : ContDiff ℝ ω g := (hm.comp contDiff_fst).prodMk contDiff_snd
    have hv : g (((f,p),0),0) = origin (field f) p := by simp [g,eq,origin,data]
    have ha := Signed.gap_analytic H
    rw [←hv] at ha
    exact fun n => (ha.comp hg.contDiffAt.analyticAt).contDiffAt
  intro i _ n
  let g := fun w : Charts m => (data (guide w.1),site m i w)
  have hg : ContDiff ℝ ω g := hm.prodMk (site_smooth m i)
  have hv : g ((f,p),0) = origin (field f) p := by simp [g,eq,origin,data]
  have ha := B.partner_smooth h
  rw [←hv] at ha
  exact (ha.comp hg.contDiffAt.analyticAt).contDiffAt

theorem chart_coeff (B : Half H) (m : ℕ) (w : Mark) (i : Fin m) :
    chart B m (w,0) i = coeff (2*i.val) (fun r => Signed.gap H (data (guide w),r)) :=
  as_coeff (fun _ _ => site_nil _ _ _) (fun _ _ => partner_nil _ _ _ _) _

theorem chart_near (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0) (m : ℕ) :
    ∀ᶠ z : Charts m in 𝓝 ((f,p),0), z.2 ∈ ordered m →
      Paired m (front H m) (site m) (partner B m) z := by
  obtain ⟨r,hr,hd⟩ := B.descending h
  obtain ⟨s,hs,hp⟩ := FourCycles.Confinement.prod_radius (B.paired h ((field_eval _ _).trans he))
  have hm : Continuous (fun z : Charts m => data (guide z.1)) :=
    (data_smooth.continuous.comp guide_smooth.continuous).comp continuous_fst
  have ht := hm.tendsto ((f,p),0)
  simp only [guide_self (w:=(f,p)) he] at ht
  have hb : ∀ᶠ z : Charts m in 𝓝 ((f,p),0), ∀ i, z.2 i < min r s := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).comp continuous_snd).continuousAt.eventually_lt_const (lt_min hr hs)
  filter_upwards [ht.eventually (hd.and hp),hb] with z hz hb ho
  have heq := (field_eval _ _).trans (guide_zero z.1)
  have hsmall (i) (hi : i < m) : site m i z ∈ Ioo 0 (min r s) := by
    rw [site,dite_eq_left hi]; exact ⟨ho.2 _,hb _⟩
  have hinc (i j) (hij : i<j) (hj : j<m) : site m i z < site m j z := by
    rw [site,site,dite_eq_left (hij.trans hj),dite_eq_left hj]
    exact ho.1 hij
  have hi (i) (hi : i < m) := hz.2 (site m i z)
    (by rw [abs_of_pos (hsmall _ hi).1];exact lt_of_lt_of_le (hsmall _ hi).2 (min_le_right _ _))
    heq (hsmall _ hi).1
  refine ⟨fun i h => (hsmall i h).1,fun i h => (hi i h).1,hinc,?_,fun i h => (hi i h).2⟩
  intro i j h₁ h₂
  exact hz.1 (Ioo_subset_Ioo_right (min_le_left _ _) (hsmall _ (h₁.trans h₂)))
    (Ioo_subset_Ioo_right (min_le_left _ _) (hsmall _ h₂)) (hinc _ _ h₁ h₂)

theorem chart_solves (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0) (m : ℕ) :
    ∀ᶠ z : Charts m in 𝓝 ((f,p),0), z.2 ∈ ordered m →
      (chart B m z=0 ↔ ∀ i, Signed.gap H (data (guide z.1),z.2 i)=0) := by
  filter_upwards [chart_near B h he m] with z hz ho
  rw [chart,(hz ho).all]
  constructor
  · intro he i
    simpa [front,site] using he i.val i.isLt
  intro he i hi
  simpa [front,site,hi] using he ⟨i,hi⟩

end Chambers.Hopf
