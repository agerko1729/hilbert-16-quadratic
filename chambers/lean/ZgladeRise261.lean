import ZgladePond261
import AscendDuneRillCanvas261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune.Glade
open FourCycles Confinement Restoration One.Stable
open Chambers.Affine
open Bautin (model)
open Bautin.Sky (Flight Roof)
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {v:Shelf.Site} {x y r t s:ℝ} {f:Coeff} {m:Plane}

namespace Spring
open Arch.Arc.Loom (Scene)
open Arch.Sap (Design Pole)
open Arch
open Arch.Knit (stem Vars key)
open Stream.Rill (shift shift_lim decrease_near)
variable (a:Design p) (V:Signed (field (model p)) (vertex p))

def readP (u:Row):Vars:=((key u.1,u.2),u.1.2.2.2)
def sceneP (a:Design p):Scene p (vertex p):=⟨a.mark,a.point,a.reg,a.solved⟩
def D (u:Row):=Knit.D (a.gap V) (readP u)
include a in
theorem start_read:readP (pt p 0)=Knit.origin (stem p):=by simp [pt,readP,a.weak.rest.level,Knit.origin]
theorem smooth:ContDiffAt ℝ 2 (D a V) (pt p 0):=by
  have he:=a.regular V
  rw [←start_read a] at he
  exact he.comp (f:=readP) _ (by unfold readP key;fun_prop)
theorem value:D a V (pt p 0)=Ascend.score p*a.fact V (stem p):=by
  rw [D,start_read a,(a.identity V).self_of_nhds,a.pressure_eq]
theorem detect:∀ᶠu in 𝓝 (pt p 0),0<u.2→∃k:ℝ,0<k∧
    (sceneP a).gap u=k*(u.1.2.2.2+u.2^2*D a V u):=by
  have ht:Tendsto readP (𝓝 (pt p 0)) (𝓝 (Knit.origin (stem p))):=by rw [←start_read a];exact (show Continuous readP by unfold readP key;fun_prop).tendsto _
  filter_upwards [ht.eventually (a.physical_norm V),
    ht.eventually ((Knit.M_smooth (a.smooth V) 1).continuousAt.eventually_mem (Ioi_mem_nhds (a.margin V)))] with u hu he hr
  exact ⟨_,mul_pos hr he,(hu hr).2⟩

def d:Shelf.Site:=(0,0,-1,0)
def step (v:Shelf.Site) (t:ℝ):Shelf.Site:=v+t • d
theorem step_eq (v:Shelf.Site) (t:ℝ):step v t=(v.1,v.2.1,v.2.2.1-t,v.2.2.2):=by
  obtain ⟨a,b,c,h⟩:=v
  simp [step,d,sub_eq_add_neg]
theorem step_weak (h:Rest p) (t:ℝ):step (codeP p) t=Knit.put (Knit.tilt (stem p) (-t)) 0:=by
  rw [step_eq,h.level];simp [Knit.put,Knit.tilt,stem,Shelf.code,sub_eq_add_neg]
theorem shift_eq (u:Row) (t:ℝ):shift d u t=(step u.1 t,u.2):=Prod.ext rfl (Stream.Rill.shift_r ..)
theorem direction (h:Summit p):0<fderiv ℝ (D a V) (pt p 0) (d,0):=by
  let g:=fun t=>Knit.tilt (stem p) (-t)
  have hg:DifferentiableAt ℝ g 0:=by unfold g Knit.tilt;fun_prop
  have he:g 0=stem p:=by simp [g]
  have hP:Arch.Sap.Design.pressure ∘ g=(fun t=>Shelf.grade p+(p.q*p.A-p.k)*t):=by
    funext t
    change (p.q*p.A-p.k)*((p.C+(1+p.q)*p.t^2)*(1-p.A)-(p.e+(-t)))+p.k*(1+p.A)^2*p.θ=_
    unfold Shelf.grade Shelf.power Shelf.red
    ring
  have hu:0<deriv (Arch.Sap.Design.pressure ∘ g) 0:=by
    rw [hP,(((hasDerivAt_id' 0).const_mul (p.q*p.A-p.k)).const_add (Shelf.grade p)).deriv,mul_one]
    exact sub_pos.mpr h.tail
  have hp:=a.slope V hg he h.fair hu
  have hi:HasDerivAt (shift d (pt p 0)) (d,0) 0:=by
    unfold Stream.Rill.shift;simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const ((d,0):Row)).const_add (pt p 0)
  have hj:=((smooth a V).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hi (Stream.Rill.shift_zero ..).symm
  have hk:(D a V ∘ shift d (pt p 0))=(fun t=>Knit.D (a.gap V) (Knit.origin (g t))):=by
    funext t
    rw [Function.comp_apply,shift_eq,pt,step_weak h.rest];rfl
  rw [hk] at hj
  exact hj.deriv.symm.trans_gt hp

include V in
theorem gain (h:Summit p):
    ∀ᶠz:Row×ℝ in 𝓝 (pt p 0,0),0<z.2→0<z.1.2→(sceneP a).gap z.1=0→
      0<(sceneP a).gap (shift d z.1 z.2):=by
  have hd:fderiv ℝ (fun u=> - D a V u) (pt p 0) (d,0)<0:=by
    rw [fderiv_fun_neg];exact neg_neg_of_pos (direction a V h)
  filter_upwards [decrease_near (smooth a V).neg hd,continuousAt_fst.eventually (detect a V),
    (shift_lim d (pt p 0)).eventually (detect a V)] with z hd hi hj ht hr he
  obtain ⟨k,hk,hi⟩:=hi hr
  rw [he,eq_comm,mul_eq_zero] at hi
  have hi:=hi.resolve_left hk.ne'
  obtain ⟨l,hl,hj⟩:=hj (by simpa only [Stream.Rill.shift_r])
  rw [hj]
  apply mul_pos hl
  have hE:(shift d z.1 z.2).1.2.2.2=z.1.1.2.2.2:=by rw [shift_eq,step_eq]
  rw [hE,Stream.Rill.shift_r,←hi]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (neg_lt_neg_iff.mp (hd ht)) (sq_pos_of_pos hr)) _
end Spring

end Chambers.Ascend.Dune.Glade
