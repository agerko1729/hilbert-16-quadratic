import TrineGuard261
import TrineTransfer261
import TrinePole261

/-! Inverse transfer of the closed compactified sweep. The
reciprocal coordinates avoid any limit argument as the affine
ordinate tends to infinity. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Lift
variable (w r : Data) (z u : ℝ) {s : Space}

def raw := ((w.highX z u,1-z/w.v),z)
def factor := (Projective.rate I₃ (w.raw z u))⁻¹
def lift := Projective.project I₃ (w.raw z u)
def back (s : Space) := w.lift (r.highZ s) (r.highU s)
def domain (K : Set Plane) := w.back r '' closure (region K)

theorem ne_raw : w.raw z u ≠ 0 := by
  intro he
  have h₁ : z=0 := congrArg Prod.snd he
  simp [raw,h₁] at he

theorem factor_pos : 0 < w.factor z u := inv_pos.mpr (Projective.rate_pos (A:=I₃) injective_id (w.ne_raw z u))
theorem lift_eq : w.lift z u=w.factor z u • w.raw z u := rfl
theorem h_lift : (w.lift z u).2=w.factor z u*z := rfl
theorem y_lift : w.highY (w.lift z u)=w.factor z u := by
  rw [w.lift_eq];simp [raw,highY];ring

theorem d_lift (hz : 0 ≤ z) : w.lift z u ∈ disk :=
  (Projective.disk_iff _).mpr ⟨Projective.project_unit (A:=I₃) injective_id (w.ne_raw z u),
    mul_nonneg (w.factor_pos z u).le hz⟩

theorem lift_pos (hz : 0 < z) : w.lift z u=Lift.up (w.place z u) := by
  have hw : 0 < (w.lift z u).2 := mul_pos (w.factor_pos z u) hz
  rw [←up_affine (w.d_lift z u hz.le) hw]
  congr 1
  rw [w.lift_eq]
  ext <;> simp [raw,highX,place,affine] <;> field_simp [(w.factor_pos z u).ne']

theorem cLift : Continuous (fun p : Plane => w.lift p.1 p.2) := by
  have he : Continuous (fun p : Plane => w.raw p.1 p.2) := by
    have hh := w.cH
    unfold raw highX;fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (Projective.project_sm (A:=I₃) injective_id (w.ne_raw p.1 p.2)).continuousAt.comp
    (f:=fun p : Plane => w.raw p.1 p.2) he.continuousAt

theorem cHighY : Continuous w.highY := by unfold highY;fun_prop

theorem cBack (hr : r.Good) (hy : 0 < r.highY s) (hw : 0 ≤ s.2) : ContinuousAt (w.back r) s := by
  have hz : ContinuousAt r.highZ s := continuousAt_snd.div r.cHighY.continuousAt hy.ne'
  have hu : ContinuousAt r.highU s :=
    ((continuousAt_fst.fst.div r.cHighY.continuousAt hy.ne').add ((continuousAt_const.sub hz).mul hz)).div
      (r.cH.continuousAt.comp hz) (hr.bounds.positive (r.highZ_nonneg hy hw)).ne'
  exact w.cLift.continuousAt.comp (f:=fun s => (r.highZ s,r.highU s)) (hz.prodMk hu)

theorem safe {K : Set Plane} (h : r.Guard K) (hr : r.Good) :
    IsCompact (w.domain r K) ∧ w.domain r K ⊆ disk ∧ ∀ q ∈ w.domain r K, 0 < w.highY q := by
  have hs := disk_compact.of_isClosed_subset isClosed_closure (region_disk K)
  refine ⟨hs.image_of_continuousOn ?_,?_,?_⟩
  · exact fun s hs => (w.cBack r hr (h.far _ hs).1 (region_disk K hs).2).continuousWithinAt
  · rintro _ ⟨s,hs,rfl⟩
    exact w.d_lift _ _ (r.highZ_nonneg (h.far _ hs).1 (region_disk K hs).2)
  rintro _ ⟨s,hs,rfl⟩;rw [back,y_lift];exact w.factor_pos _ _

theorem inside {K : Set Plane} (hw : w.Good) (hr : r.Good) (hs : s ∈ disk)
    (he : 0 < s.2) (hy : 0 < w.Y (affine s)) (hi : w.transfer r (affine s) ∈ inner K) : s ∈ w.domain r K := by
  let p := w.transfer r (affine s)
  have hz : 0 < w.pz (affine s) := one_div_pos.mpr hy
  have hs' : up p ∈ region K := ⟨up_disk _,up_pos _,by rw [affine_up];exact hi⟩
  refine ⟨up p,subset_closure hs',?_⟩
  rw [back,r.affineZ (up_pos _).ne',r.affineU (up_pos _).ne',affine_up]
  unfold p transfer
  rw [r.z_at,hr.u_at hz,w.lift_pos _ _ hz,hw.recover hy,up_affine hs he]

end Chambers.Trine.Data