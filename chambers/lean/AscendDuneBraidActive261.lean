import AscendDuneBraidSignal261
import AscendDuneRillPress261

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
namespace Braid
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
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
open Arch.Arc
open Motion (col Q)
open Joint (loc)

open Joint (Maps)
open Arch.Arc.Loom (Scene)
open Stream
variable {σ:Plane} {J:Maps} {D:Point→ℝ} {β:Point}

def push (p:Params) (s t:ℝ):Point:=Joint.pivot p 0 - s • shear - t • bias
theorem speed_eq (hp:Sun p) (s t:ℝ):
    (0,Rill.speedF p (Rill.wind p s (-t)))=push p s t:=by
  rw [Rill.speedF_eq hp,push,neg_smul,sub_eq_add_neg _ (t • bias)]
theorem force_eq (p:Params) (σ:Plane):forceDir p σ=push p (κ p*σ.2) (κ p*σ.1):=by
  unfold push forceDir Joint.pivot
  simp only [mul_zero,zero_smul,sub_zero,add_smul]
  module
theorem credit (h:Joint.Regular J p D β) (w:Sun p) (hb:β.2=base p)
    (hz:D β=0) (he:col D rad β=0) (hk:0<κ p):0<col D (Joint.pivot p 0) β:=by
  have ht:0<col D (forceDir p (0,0)) β:=by
    apply pressure_pos (U:=fun _=>0) h w hb hz he hk
    intro t ht;have hu:=h.upper t ht
    exact ⟨differentiableAt_const _,by simp [cost,force];positivity⟩
  simpa [force_eq,push] using ht
theorem active (u:Bautin.Sky.Flight p) (h:Joint.Regular J p D β) (w:Sun p) (hb:β.2=base p)
    (hz:D β=0) (he:col D rad β=0) (hk:0<κ p) (hw:p.q<1/2) (hs:0≤s) (ht:0<t)
    (hd:col D (push p s t) β=0):
    ∃l:Lift u,∃r>0,∀y,0<y→ l.act (push p s t).2 y≤ -r*(1+y):=by
  let σ:Plane:=(t/κ p,s/κ p)
  have h₀:forceDir p σ=push p s t:=by
    rw [force_eq];simp only [σ,mul_div_cancel₀ _ hk.ne']
  rw [←h₀] at hd ⊢
  exact strong u h w hb hz he hk hw (div_pos ht hk) (div_nonneg hs hk.le) hd
theorem prepare (a:Thread p m) (hp:Sun p) (hx:Cross p m x) (hd:deriv (Δ p m) x=0):
    ∃J:Maps, Joint.Regular J p a.val (loc p x) ∧ a.val (loc p x)=0 ∧ col a.val rad (loc p x)=0:=by
  have hu:AnalyticAt ℝ a.val (loc p x):=(a.reg hx.ray hx.zero).1
  have hr:col a.val rad (loc p x)=0:=by
    unfold loc
    rw [←radial (D:=a.val) hu.differentiableAt]
    simpa only [Load.Thread.here] using hd
  have he:Cross p (a.mark (base p)) x:=a.point.symm ▸ hx
  have h₀:a.val (loc p x)=0:=sub_eq_zero.mpr he.fix
  obtain ⟨w⟩:=Joint.raw a.smooth he.pos he.zero he.ray h₀
  obtain ⟨q,hq⟩:=w.regular hp.range

  exact ⟨q,hq,h₀,hr⟩
theorem incident (u:Bautin.Sky.Flight p) (hp:Sun p) (hw:p.q<1/2) (hH:Stream.Rill.H p<0)
    (a:Scene p m) (hx:Cross p m x) (hd:deriv (Δ p m) x=0) (hs:0≤s) (ht:0<t)
    (hg:fderiv ℝ a.gap (Rill.pt p x) (Rill.crosswind p (Rill.wind p s (-t)),0)=0):
    ∃l:Lift u,∃r>0,∀y,0<y→ l.act (Rill.speedF p (Rill.wind p s (-t))) y≤ -r*(1+y):=by
  have hk:0<κ p:=div_pos (neg_pos.mpr hH) hp.pos
  obtain ⟨J,hJ,h₀,hr⟩:=prepare a.thread hp hx hd
  rw [Rill.impulse _ hp hx,speed_eq hp] at hg
  have h:=active u hJ hp rfl h₀ hr hk hw hs ht hg
  rw [←speed_eq hp] at h
  exact h

end Braid
end Chambers.Ascend.Dune
