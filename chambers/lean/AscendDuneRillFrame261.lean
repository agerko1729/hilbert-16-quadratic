import AscendDuneRillGuard261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}
open scoped ContDiff

variable {u:Base} {i:Plane}
def read (p:Params):Base:=(p.A,total p,H p)
def frame (c:Params) (u:Base):Shelf.Site:=((c.q,c.C),u.1,(c.C+(1+c.q)*c.t^2)*(1-u.1)-u.2.1,u.2.2)
def body (c:Params) (u:Base):=param (frame c u)
@[simp] theorem record (c:Params) (u:Base):codeP (body c u)=frame c u:=Shelf.record _
theorem frame_reg (c:Params):ContDiff ℝ ω (frame c):=by unfold frame;fun_prop
theorem frame_read (h:Sun p):frame p (read p)=codeP p:=by
  have hu:=p.interpolate_e h.pos h.bank.ne'
  have he:(p.C+(1+p.q)*p.t^2)*(1-p.A)-total p=p.e:=by
    unfold total;linarith only [hu]
  simp only [frame,read,H,he,Shelf.code,height_eq h.range]
theorem body_read (h:Sun p):body p (read p)=p:=by unfold body;rw [frame_read h,Shelf.recover]
theorem sun (h:Sun c) (hu:0<u.1):Sun (body c u):=⟨hu,h.left,h.right,h.down,h.gap⟩
theorem h_val (h:Sun (body c u)):H (body c u)=u.2.2:=by
  unfold H;rw [height_eq h.range,body,Shelf.height_form];rfl
theorem b_val (h:Sun (body c u)):total (body c u)=u.2.1:=by
  have hu:=(body c u).interpolate_e h.pos h.bank.ne'
  change (c.C+(1+c.q)*c.t^2)*(1-u.1)-u.2.1=(c.C+(1+c.q)*c.t^2)*(1-u.1)-(body c u).β-(body c u).α at hu
  unfold total;linarith only [hu]
theorem read_body (h:Sun (body c u)):read (body c u)=u:=by rw [read,b_val h,h_val h];rfl
theorem bind (c:Params) (v u:Base):body (body c v) u=body c u:=rfl
def poly (p:Params) (i:Plane) (z:Base×ℝ):=
  (z.1.1-z.2)*((z.1.2.1-weight i z.2)*z.2^2-Pi (body p z.1) z.2)+z.1.2.2*z.2^2
theorem form_poly (h:Sun (body p u)):poly p i (u,y)=floor (body p u) i y:=by
  unfold floor;rw [b_val h,h_val h];rfl
theorem poly_reg (p:Params):ContDiff ℝ ω (fun z:Plane×(Base×ℝ)=>poly p z.1 z.2):=by
  unfold poly weight Pi L body frame Shelf.form Params.t
  dsimp;fun_prop
theorem poly_smooth (p:Params) (i:Plane):ContDiff ℝ ω (poly p i):=(poly_reg p).comp (contDiff_const.prodMk contDiff_id)
theorem poly_base (w:Sun p):poly p i (read p,y)=floor p i y:=by
  rw [form_poly (by rw [body_read w];exact w),body_read w]
theorem ray_val (h:Sun p) (t:ℝ):read (cool p t)=(p.A,total p,H p+t):=by
  unfold read total H;rw [sum_up,force_up];rfl
theorem vertical (h:Sun p) (t:ℝ):body p (p.A,total p,H p+t)=cool p t:=by
  rw [←ray_val h]
  exact body_read (p:=cool p t) ⟨h.pos,h.left,h.right,h.down,h.gap⟩

end Stream.Rill
end Chambers.Ascend.Dune
