import AscendDuneLeePoint261
import AscendDuneBay261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

namespace Bay
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Lee Flight)
variable {p : Params} {m : Plane} {G : Orbit} {s x y : ℝ} {z : ℝ → Space}
theorem before (h : Bay p m) (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
    (hx : 0<x) (h₀ : affine (z 0)=launch m x) :
    ∃ d, d<0 ∧ ∀ t∈Ioo d 0, (affine (z t)).2<m.2 := by
  have hv : HasDerivAt (fun t => (affine (z t)).2) ((z 0).2*(vel (model p) (affine (z 0))).2) 0 :=
    (hz.affine_rate hw.ne').snd
  let y := fun t => (affine (z t)).2-m.2
  have hpos : 0<deriv y 0 := by
    rw [(hv.sub_const _).deriv,h₀,←evalu,h.launch_rate]
    exact mul_pos hw (mul_pos hx h.upper)
  have he : y 0=0 := by simp [y,h₀,launch]
  have hh := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos he
  have hr : ∀ᶠ t in 𝓝[<] (0:ℝ), (affine (z t)).2<m.2 := by
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
    exact sub_neg.mp (sign_eq_neg_one_iff.mp (ht.trans (sign_neg (sub_neg.mpr hn))))
  exact mem_nhdsLT_iff_exists_Ioo_subset.mp hr

variable (h:Bay p m)
def lip (_h : Bay p m) (u : Lee p) := u.path m.2-m.1
theorem lip_at (u : Lee p) (x : ℝ) : launch m x∈u.sector ↔ x<h.lip u := by
  change 0<(launch m x).2 ∧ 0<u.span (launch m x) ↔ _
  have he : (launch m x).2=m.2 := by simp [launch]
  rw [u.span_eq _ (he.symm ▸ h.upper),he,mul_pos_iff_of_pos_right h.upper]
  simp only [h.upper,true_and,lip]
  change 0<u.path m.2-(m.1+x) ↔ _
  constructor <;> intro hh <;> linarith only [hh]

theorem stay (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
    (u : Lee p) (hx : x≤h.lip u) (h₀ : affine (z 0)=launch m x) :
    ∀ t, t<0 → z t∈u.inside := by
  intro t ht
  rcases hx.lt_or_eq with e|e
  · exact u.remains hz ⟨hw,h₀.symm ▸ (h.lip_at u _).mpr e⟩ ht.le
  have hy : 0<(affine (z 0)).2 := by rw [h₀];simpa [launch] using h.upper
  have he : u.span (affine (z 0))=0 := by
    rw [u.span_eq _ hy,h₀,e]
    simp [launch,lip]
  have hd := u.span_rate hz 0 hw hy
  have hu:=before_pos hd (by
    rw [he,mul_zero,zero_sub];exact neg_neg_of_pos (mul_pos (mul_pos hw hy) (u.pos hy))) he
  have hh := (hz.affine_rate hw.ne').continuousAt.snd.eventually_mem (Ioi_mem_nhds hy)
  obtain ⟨a,ha,hh,hu⟩ := ((show ∀ᶠ r in 𝓝[<] (0:ℝ),r∈Ioo t 0 from Ioo_mem_nhdsLT ht).and
    ((hh.filter_mono nhdsWithin_le_nhds).and hu)).exists
  exact u.remains hz ⟨hz.height_pos hw a,hh,hu⟩ ha.1.le
end Bay
namespace Inlet
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Lee Flight)
variable {p : Params} {m : Plane} {G : Orbit} {s x y : ℝ} {z : ℝ → Space}
theorem within (h : Bay p m) (u : Lee p) (hpos : 0<h.lip u) (hp : p.field.PeriodicOrbit G)
    (hs : Surrounds G m) : G⊆u.sector := by
  obtain ⟨r,hr,hl⟩ : ∃ r, 0<r ∧ launch m (-r)∈G := by
    obtain ⟨v,hv,hn,⟨T,hT,hP⟩,rfl⟩ := hp
    let L : Loop p.field := ⟨v,hv,hn,T,hT,hP⟩
    simpa only [neg_one_mul] using NestAnnulus.ray_hit L hs (-1) (by norm_num)
  have h₁ := (h.lip_at u _).mpr ((neg_neg_of_pos hr).trans hpos)
  obtain ⟨z,T,hz,hz'⟩ := Lift.of_periodic (f:=model p) (model_field p ▸ hp)
  have hv : Lift.up (launch m (-r))∈range z := hz'.symm ▸ mem_image_of_mem _ hl
  obtain ⟨t,ht⟩ := hv
  have hh : z t∈u.inside := by
    rw [ht]
    exact ⟨Wheel.up_pos _,by rwa [Lift.affine_up]⟩
  intro a ha
  obtain ⟨s,hs⟩ : Lift.up a∈range z := hz'.symm ▸ mem_image_of_mem _ ha
  obtain ⟨b,hb,he⟩ := hz.periodic.exists_mem_Ioc hz.pos s (t-T)
  have hw : affine (z s)∈u.sector := by
    have hb':b≤t:=by linarith only [hb.2]
    simpa [←he] using (u.remains hz.toTrajectory hh hb').2
  rwa [hs,Lift.affine_up] at hw

end Inlet
end Chambers.Ascend.Dune
