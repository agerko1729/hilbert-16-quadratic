import ZephyrCliffTall261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Cliff
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Tent Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s:ℝ} {v:ChartZ}
open Skies.Median.Haven.Hazel (pushes bare)
local notation "DataV" => Skies.Median.Haven.Hazel.Data
open Course (Lift)
open Plateau (Permit Head)
variable {k:Base}

def path (k:Base) (v:ChartZ) (s:ℝ):ChartZ:=
    ((v.1.1,v.1.2-s*k.1),v.2.1-s,v.2.2.1-s*k.2.1,v.2.2.2-s*k.2.2)
def turn (k:Base) (v:ChartZ):DataV:=
    (1,k.1,k.2.1,-(2*v.1.2*v.2.1+v.2.2.1)-v.2.1*(v.2.1*k.1+k.2.1)+k.2.2)
def test (k:Base) (v:ChartZ):Plateau.Test:=(v,k.1,bare (turn k v))
@[simp] theorem start (k:Base) (v:ChartZ):path k v 0=v:=by simp [path]
theorem path_reg (k:Base):ContDiff ℝ ω (fun u:ChartZ×ℝ=>path k u.1 u.2):=by unfold path;fun_prop
theorem test_reg:Continuous (fun w:Base×ChartZ=>test w.1 w.2):=by unfold test bare turn;dsimp;fun_prop
theorem track (k:Base) (v:ChartZ) (t:ℝ):
    Skies.Median.Haven.Hazel.Track (param ∘ path k v) (-turn k (path k v t)) t:=by
  have ht:=hasDerivAt_id' t
  have ha:=ht.const_sub v.2.1
  have hc:HasDerivAt (fun s=>v.1.2-s*k.1) (-k.1) t:=by simpa using (ht.mul_const k.1).const_sub v.1.2
  have he:HasDerivAt (fun s=>v.2.2.1-s*k.2.1) (-k.2.1) t:=by simpa using (ht.mul_const k.2.1).const_sub v.2.2.1
  have hj:HasDerivAt (fun s=>v.2.2.2-s*k.2.2) (-k.2.2) t:=by simpa using (ht.mul_const k.2.2).const_sub v.2.2.2
  refine ⟨fun _=>rfl,neg_ne_zero.mpr one_ne_zero,ha,hc,he,?_⟩
  apply (((ha.fun_mul ((hc.fun_mul ha).fun_add he)).const_sub ((1+v.1.1)*(1+2*v.1.1)⁻¹^2)).fun_add hj).congr_deriv
  simp only [path,turn,Prod.snd_neg];ring
def plan (p:Params) (a b:ℝ):Base:=(a,a*(1-p.A)-(p.C+(1+p.q)*p.t^2)+Plateau.scale p*Stream.Rill.drift p p.β,b)
theorem permit (w:Head p) (h:Air p) (hs:s<0):Permit (test (plan p s 0) (codeP p)):=by
  have hw:=w.permit h.toGood h.angle hs
  rw [w.impulse] at hw
  have hr:bare (turn (plan p s 0) (codeP p))=(1,s*(1-p.A)-(p.C+(1+p.q)*p.t^2)+Plateau.scale p*Stream.Rill.drift p p.β,
    -(2*p.C*p.A+p.e)-p.A*(s-(p.C+(1+p.q)*p.t^2)+Plateau.scale p*Stream.Rill.drift p p.β)):=by
    simp only [bare,turn,plan,Shelf.code,add_zero];congr 2;ring
  unfold test;rw [hr];exact hw
end Chambers.Ascend.Dune.Zephyr.Cliff