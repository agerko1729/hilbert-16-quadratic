import AscendDuneStitchAngle261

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
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Stitch
open Ends (Border)
local notation "bp"=>Ascend.base
local notation "turn"=>Channel.turn
local notation "duration"=>Channel.duration
variable {i :ℝ}

namespace Knob
open scoped ContDiff
open FlatSheet (axis coords signs Mark)
open Shelf (grade label forcing)
variable (a:Mark p) (H:Signed (field (model p)) (vertex p)) {u:Point}
local notation "oP" => Joint.loc

def normGap (u:Point):=a.gap H (signs p u.2 u.1)
def rawGap (z:Point):=Δ (fit p z.2) (a.map z.2) z.1
def proj (w:Base):Plane:=(w.1,w.2.1)
def root (p:Params)(z:Point):Point:=(z.1,liftSheet p (proj z.2))
theorem raw (h:0<u.1) (he:0<u.1→HasRay (fit p (coords p (signs p u.2 u.1))).field (a.map (coords p (signs p u.2 u.1))) u.1 ∧
    Δ (fit p (coords p (signs p u.2 u.1))) (a.map (coords p (signs p u.2 u.1))) u.1=u.1*normGap a H u):
    rawGap a u=u.1*normGap a H u:=by
  simpa only [FlatSheet.marks,rawGap] using (he h).2
theorem signT (a:Mark p):Tendsto (fun v:Point=>signs p v.2 v.1) (𝓝 (loc p 0)) (𝓝 (FlatSheet.origin (FlatSheet.axis p))):=by
  have he:= (FlatSheet.signs_cont p).tendsto (loc p 0)
  simp only [loc,FlatSheet.signs_eq a.focus] at he
  exact he
theorem norm_reg:AnalyticAt ℝ (normGap a H) (loc p 0):=by
  have h:ContDiff ℝ ω (fun v:Point=>signs p v.2 v.1):=by unfold signs Ascend.height ceiling;fun_prop
  exact ((H.gap_analytic.comp_of_eq a.args_reg a.args_base).comp_of_eq h.contDiffAt.analyticAt
    (FlatSheet.signs_eq a.focus))
theorem matched:∀ᶠu in 𝓝 (loc p 0),0<u.1→ rawGap a u=u.1*normGap a H u:=
  ((signT a).eventually (a.physical H)).mono fun _ he hp=>raw a H hp he
theorem lift0 (a:Mark p):liftSheet p (proj (bp p))=bp p:=by
  change liftSheet p (FlatSheet.axis p)=bp p
  rw [←FlatSheet.weak_eq];exact FlatSheet.base_eq a.focus
theorem project (a:Mark p):Tendsto (root p) (𝓝 (loc p 0)) (𝓝 (loc p 0)):=by
  have he:Continuous (root p):=by unfold root proj liftSheet ceiling;fun_prop
  have hh:root p (loc p 0)=loc p 0:=by simp [root,loc,lift0 a]
  simpa [hh] using he.tendsto (loc p 0)
theorem projT:Tendsto (fun v:Point=>proj v.2) (𝓝 (loc p 0)) (𝓝 (FlatSheet.axis p)):=
  (continuousAt_snd.fst.prodMk continuousAt_snd.snd.fst).tendsto

theorem jump (u:Point):normGap a H u=normGap a H (root p u)+
      Ascend.height p u.2 * FlatSheet.M (a.gap H) (signs p u.2 u.1):=by
  have he:signs p (root p u).2 (root p u).1=((proj u.2,u.1),0):=by
    simp [signs,root,liftSheet,proj,Ascend.height]
  rw [normGap,normGap,he];exact FlatSheet.divided ..

theorem height (he:Focused.strength p<5):∀ᶠu in 𝓝 (loc p 0),u.1=0→
    normGap a H u=Ascend.height p u.2 * FlatSheet.M (a.gap H) (signs p u.2 u.1):=by
  filter_upwards [(signT a).eventually (FlatSheet.factor ((a.jet_weak H he).mono (fun _ h=>h.1)))] with u hu he
  change normGap a H u=Ascend.height p u.2*_+u.1^2*_ at hu
  simpa [he] using hu
theorem anchor (h:Focused p) (w:LargerSide p):Rest p:=⟨sky w,h.pole,h.amplitude,h.positive⟩

theorem clear (h:Rest p) (hθ:p.θ<0) (hp:0≤Ascend.score p) (hx:y∈Ioc 0 x) (he:Duets.Stem p (vertex p) x)
    (ht:0<Δ p (vertex p) x):0<Δ p (vertex p) y:=by
  by_contra! hn
  have h₁:y<x:=hx.2.lt_of_ne (by rintro rfl;exact ht.not_ge hn)
  have hs:=he.part hx.1
  obtain ⟨t,hr,hZ,hD⟩:=find_cross true (f:=Δ p (vertex p)) h₁
    (fun t hu=>((hs t hu).regular h.zero).1.sub analyticAt_id) ⟨hn,ht.le⟩
  exact (terminal_falls h hθ hp t ⟨h.zero,h.pos,hs _ hr,sub_eq_zero.mp hZ⟩).not_ge hD

end Knob

end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
