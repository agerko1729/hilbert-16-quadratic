import AscendDunePlateauFind261
import AscendDunePlateauWind261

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

theorem chi_reg (hs:0<s) (hn:0<ledge p s) (hk:0<p.k):ContDiffAt ℝ 1 (chi p) s:=by
  have hl:ContDiffAt ℝ 1 (ledge p) s:=by unfold ledge;fun_prop
  unfold chi depth;fun_prop (disch:=positivity)
theorem fall_reg (hs:0<s) (hn:0<ledge p s) (hk:0<p.k):ContinuousAt (fall p) s:=by
  have hd:=(depthD hs hn).continuousAt
  have hl:ContinuousAt (ledge p) s:=by unfold ledge;fun_prop
  unfold fall;fun_prop (disch:=positivity)
open Arch.Knit (Key)
def step (p:Params) (a:ℝ) (w:Key×ℝ):Key:=
  ((w.1.1.1,w.1.1.2+chi p w.2-chi p a),w.1.2.1+w.2-a,w.1.2.2)
@[simp] theorem step_zero (p:Params) (a:ℝ) (v:Key):step p a (v,a)=v:=by simp [step]
theorem step_point (p:Params) (a t:ℝ):step p a (loc (point p a) 0,t)=loc (point p t) 0:=by
  change ((p.q,(p.C-p.θ+chi p a)+chi p t-chi p a),a+t-a,(0:ℝ))=((p.q,p.C-p.θ+chi p t),t,0)
  ring_nf
theorem step_reg (h:Head p) (ha:p.A≤a) (v:Key):ContDiffAt ℝ 1 (step p a) (v,a):=by
  have hC:=chi_reg (h.pos.trans_le ha) (h.here ha) h.toSun.k_pos
  have hc:ContDiffAt ℝ 1 (fun w:Key×ℝ=>chi p w.2) (v,a):=hC.comp (v,a) contDiffAt_snd
  unfold step;fun_prop
local notation "home"=> (loc (point p a) 0,a)
namespace Platform
variable (j:Platform (point p a))

def sail:=j.pack ∘ step p a
def tide (v:Key) (t:ℝ):=param (j.sail (v,t))
def land (w:Key×ℝ):=base (j.tide w.1 w.2)
def vel (w:Key×ℝ):=fderiv ℝ j.land w (0,1)
theorem sail_here:j.sail home=codeP (point p a):=by rw [sail,Function.comp_apply,step_zero,j.pack_zero]
theorem sail_reg (h:Head p) (ha:p.A≤a):ContDiffAt ℝ 1 j.sail home:=by
  have hd:ContDiffAt ℝ 1 j.pack (step p a home):=by rw [step_zero];exact j.pack_reg
  exact hd.comp home (step_reg h ha _)
theorem land_reg (h:Head p) (ha:p.A≤a):ContDiffAt ℝ 1 j.land home:=by
  have hq:0<(j.sail home).1.1:=h.left
  have hc:ContDiffAt ℝ 1 (fun u:Shelf.Site=>base (param u)) (j.sail home):=by
    simp only [base,Shelf.form];fun_prop (disch:=positivity)
  exact hc.comp home (j.sail_reg h ha)
theorem vel_reg (h:Head p) (ha:p.A≤a):ContinuousAt j.vel home:=
  ((j.land_reg h ha).continuousAt_fderiv (by decide)).clm_apply continuousAt_const
theorem velD {w:Key×ℝ} (h:DifferentiableAt ℝ j.land w):
    HasDerivAt (fun t=>base (j.tide w.1 t)) (j.vel w) w.2:=by
  rcases w with ⟨v,t⟩
  exact h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t v).prodMk (hasDerivAt_id' t))
theorem direct {w:Key×ℝ} (h:DifferentiableAt ℝ j.land w):(j.vel w).1=1:=by
  have he:HasDerivAt (fun t=>(j.tide w.1 t).A) (j.vel w).1 w.2:=(j.velD h).fst
  apply he.unique
  exact ((hasDerivAt_id' w.2).const_add w.1.2.1).sub_const a
theorem skyD' {w:Key×ℝ} (hs:0<w.2) (hn:0<ledge p w.2) (hk:0<p.k):
    HasDerivAt (fun t=>(j.tide w.1 t).C) (fall p w.2) w.2:=
  ((chiD hs hn hk).const_add w.1.1.2).sub_const (chi p a)
end Platform
end Plateau

end Chambers.Ascend.Dune
