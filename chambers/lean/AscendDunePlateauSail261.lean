import AscendDunePlateauPermit261
import AscendDunePlateauLocal261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D


namespace Plateau
open Arch.Arc
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
open Arch.Knit (Key)
local notation "home"=> (loc (point p a) 0,a)
namespace Platform
variable (j:Platform (point p a))

open Arch.Arc.Loom.Boom.Splash (Travel)
def testPath (w:Key×ℝ):Test:=(j.sail w,fall p w.2,j.vel w)
theorem certified (h:Head p) (ha:a∈Ico p.A (idx p)):Permit (j.testPath home):=by
  rw [testPath,j.sail_here,j.velocity h ha]
  exact (h.path (Ico_subset_Icc_self ha)).permit j.u.weak.toGood (h.strict ha) (h.negative ha.1)
theorem path_cont (h:Head p) (ha:p.A≤a):ContinuousAt j.testPath home:=by
  have hd:=fall_reg (h.pos.trans_le ha) (h.here ha) h.toSun.k_pos
  exact (j.sail_reg h ha).continuousAt.prodMk ((hd.comp (f:=fun w:Key×ℝ=>w.2) (x:=home) continuousAt_snd).prodMk (j.vel_reg h ha))
theorem travels {w:Key×ℝ} (hs:0<w.2) (hn:0<ledge p w.2) (hk:0<p.k)
    (hD:DifferentiableAt ℝ j.land w) (h:Permit (j.testPath w)):
    Travel (j.tide w.1) (charge (j.testPath w)) (force (j.testPath w)) (scale (j.tide w.1 w.2)) w.2:=by
  let c:=j.tide w.1 w.2
  let z:=j.testPath w
  have hb:0<scale c:=h.forward
  have hv:scale c • charge z=j.vel w:=by
    change scale c • ((scale c)⁻¹ • j.vel w)=_
    rw [smul_smul,mul_inv_cancel₀ hb.ne',one_smul]
  have he:scale c*force z=fall p w.2:=mul_div_cancel₀ _ hb.ne'
  have hx:(charge z).1≠0:=by
    change (scale c)⁻¹*(j.vel w).1≠0
    rw [j.direct hD,mul_one];exact inv_ne_zero hb.ne'
  have hu:HasDerivAt (fun t=>base (j.tide w.1 t)) (scale c • charge z) w.2:=by rw [hv];exact j.velD hD
  exact ⟨⟨fun _=>rfl,fun _=>rfl,hx,hb,hu.fst,hu.snd.fst,hu.snd.snd⟩,he.symm ▸ j.skyD' hs hn hk⟩
theorem enables (h:Head p) (ha:a∈Ico p.A (idx p)):
    ∀ᶠw in 𝓝 home,ContinuousAt j.sail w ∧ (0<w.1.2.2→Carries (j.tide w.1) w.1.2.2 w.2):=by
  have hf:ContinuousAt (fun w:Key×ℝ=>ledge p w.2) home:=by unfold ledge;fun_prop
  have hc:Tendsto (step p a) (𝓝 home) (𝓝 (loc (point p a) 0)):=by
    simpa only [step_zero] using (step_reg h ha.1 (loc (point p a) 0)).continuousAt.tendsto
  filter_upwards [(j.path_cont h ha.1).eventually (j.certified h ha).near,
    (j.land_reg h ha.1).eventually (by simp),(j.sail_reg h ha.1).eventually (by simp),
    hc.eventually j.cycles,continuousAt_snd.eventually_mem (Ioi_mem_nhds (h.pos.trans_le ha.1)),
    hf.eventually_mem (Ioi_mem_nhds (h.here ha.1))] with w hP hD hS hX hs hn
  have hD:=hD.differentiableAt (by decide)
  exact ⟨hS.continuousAt,fun hx=>⟨hP.toGood,hP.theta,hX hx,_,_,_,j.travels hs hn h.toSun.k_pos hD hP,
    hP.push (j.direct hD)⟩⟩
end Platform
end Plateau

end Chambers.Ascend.Dune
