import AscendDunePlateauSolve261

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
open Arch
open Arch.Knit (Key stem put rail raise Graph)
open FourCycles.Confinement (Signed)
local notation "DN"=>Arch.Knit.D

structure Platform (p:Params) where
  u:Twig.Design p
  H:Signed (field (model p)) (vertex p)
  G:Graph (DN (u.gap H)) (stem p)
  E:Key→ℝ
  smooth:ContDiffAt ℝ 1 E (loc p 0)
  origin:E (loc p 0)=0
  test:∀ᶠw in 𝓝 (loc p 0),equation p G.Y (w,E w)=0
  detects:∀ᶠw in 𝓝 (loc p 0,0),equation p G.Y w=0→E w.1=w.2
theorem platform (h:Head p) (w:Good p) (ht:0<p.θ):Nonempty (Platform p):=by
  let k:Twig.Pole p:=⟨w,h.zero,h.large.ne'⟩
  obtain ⟨u⟩:=Twig.exists_design k
  obtain ⟨H⟩:=k.zeroTrace.sectionFlow
  obtain ⟨G⟩:=Knit.solve (u.regular H)
  have ha:p.q*p.A<p.k:=sub_pos.mp (pos_of_mul_pos_right (h.eqn.trans_gt
    (mul_pos (mul_pos h.toSun.k_pos (sq_pos_of_pos (add_pos zero_lt_one h.pos))) ht)) h.away.le)
  obtain ⟨E,he,h₀,ht,hd⟩:=solve (equation_reg u H G) (equation_slope u H G h.score ha).ne
  rw [zero_test u H G h.score] at ht hd
  exact ⟨⟨u,H,G,E,he,h₀,ht,hd⟩⟩

abbrev Row:=Shelf.Site×ℝ
def key (w:Row):=loc (param w.1) w.2
def vars (w:Row):Knit.Vars:=((Knit.key w.1,w.2),w.1.2.2.2)
def read (p:Params) (w:Row):Key×ℝ:=(key w,w.1.2.2.1-p.e)
theorem read_eq (p:Params) (w:Row):findRow p (read p w)=(vars w).1:=by
  change ((w.1.1,w.1.2.1,p.e+(w.1.2.2.1-p.e)),w.2)=((w.1.1,w.1.2.1,w.1.2.2.1),w.2)
  rw [add_sub_cancel]
theorem key_cont:Continuous key:=by
  change Continuous (fun w:Row=>(w.1.1,w.1.2.1,w.2));fun_prop
theorem vars_cont:Continuous vars:=by unfold vars Knit.key;fun_prop
namespace Platform
variable (j:Platform p)
def row (v:Key):=findRow p (v,j.E v)
def lift (v:Key):Knit.Vars:=(j.row v,raise j.G.Y (j.row v))
def pack (v:Key):Shelf.Site:=Knit.frame (j.lift v)
def body (v:Key):=param (j.pack v)
theorem row_zero:j.row (loc p 0)=(stem p,0):=by rw [row,j.origin,row_here]
theorem lift_zero:j.lift (loc p 0)=Knit.origin (stem p):=by simp [lift,j.row_zero,raise,Knit.origin]
theorem pack_zero:j.pack (loc p 0)=codeP p:=by rw [pack,j.lift_zero,Knit.frame_origin j.u.weak.rest]
theorem body_zero:j.body (loc p 0)=p:=by rw [body,j.pack_zero,Shelf.recover]
theorem row_reg:ContDiffAt ℝ 1 j.row (loc p 0):=by
  have he:=j.smooth;unfold row findRow;fun_prop
theorem lift_reg:ContDiffAt ℝ 1 j.lift (loc p 0):=by
  have hr:=j.row_reg
  have hg:ContDiffAt ℝ 1 j.G.Y (j.row (loc p 0)):=by rw [j.row_zero];exact j.G.reg.of_le (by decide)
  exact hr.prodMk ((hr.snd.pow 2).mul (hg.comp _ hr))
theorem pack_reg:ContDiffAt ℝ 1 j.pack (loc p 0):=
  (Knit.frame_reg.contDiffAt.of_le le_top).comp (loc p 0) j.lift_reg
theorem cycles:∀ᶠv in 𝓝 (loc p 0),0<v.2.2→∃m,Cross (j.body v) m v.2.2 ∧ deriv (Δ (j.body v) m) v.2.2=0:=by
  have hd:=j.u.behaves j.H j.G
  rw [←j.lift_zero] at hd
  filter_upwards [j.lift_reg.continuousAt.eventually hd,j.test] with v hv ht hx
  obtain ⟨he,hh⟩:=hv hx
  have hz:=he.mpr rfl
  exact ⟨_,hz,(hh hz).mpr ht⟩
end Platform
end Plateau

end Chambers.Ascend.Dune
