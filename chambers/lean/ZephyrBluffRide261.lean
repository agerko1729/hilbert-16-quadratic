import ZephyrBluffSeed261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Bluff
open Stream.Rill Brook
open Arch.Arc.Loom (Scene)
variable {t R:ℝ} {a:Scene p (vertex p)}
variable {L T:ℝ}
def shift (p:Params) (v:Shelf.Site) (s:ℝ):=v-codeP p+road p s
theorem flat (h:High p) (hp:Good p) (t:ℝ):(shift p v t).2.2.2=v.2.2.2:=by
  have he: (codeP p).2.2.2=0:=(hp.rest h.pole).level
  change v.2.2.2-(codeP p).2.2.2+0=v.2.2.2
  rw [he,sub_zero,add_zero]
theorem speed (h:High p) (ht:p.A≤t):HasDerivAt (shift p v) (deriv (road p) t) t:=
  (h.roadD ht).differentiableAt.hasDerivAt.const_add _
structure Frame (a:Scene p (vertex p)) (L R:ℝ) (w:Shelf.Site×ℝ):Prop where
  dock:Dock (param w.1) (a.mark w.1) R
  glow:0<Δ (param w.1) (a.mark w.1) L
  force:(param w.1).field.trace (a.mark w.1)<0→∀x,Cross (param w.1) (a.mark w.1) x→deriv (Δ (param w.1) (a.mark w.1)) x=0→
      L<x∧DifferentiableAt ℝ a.gap (w.1,x) ∧ 0<fderiv ℝ a.gap (w.1,x) (deriv (road p) w.2,0)
theorem ride (h:High p) (hp:Good p) (hL:0<L) (hI:Stays 1 true f (param v))
    (hF:∀t∈Icc p.A T,Frame a L R (shift p v t,t)):
    ∀t∈Icc p.A T,Stays 1 true f (param (shift p v t)):=by
  let g:=shift p v
  have hi:Stays 1 true f (param (g p.A)):=by simpa [g,shift,h.first hp] using hI
  apply Duets.forever (Q:=fun t=>Stays 1 true f (param (g t))) hi
  · intro u hu hh
    exact ((speed h hu.1).continuousAt.eventually hh.near).mono fun _ hx _=>hx
  intro t ht hh
  have hk:=hF t (Ioc_subset_Icc_self ht)
  have k:Dock (param (g t)) (a.mark (g t)) R:=hk.dock
  have hg:(param (g t)).field.trace (a.mark (g t))<0:=by
    apply k.toGood.heat (b:=true) k.upper k.zero
    rw [height_eq k.range,Shelf.height_form,show g t=shift p v t from rfl,flat h hp]
    exact hI.1.height
  have hT:=attached_left ht.1 (speed (v:=v) h ht.1.le).continuousAt hh
  have hard:Hard (param (g t)) (a.mark (g t)):=by
    intro x hx he
    obtain ⟨hxL,hs,hj⟩:=hk.force hg x hx he
    have hd:0<deriv (fun u=>a.gap (g u,x)) t:=
      (hs.hasFDerivAt.comp_hasDerivAt_of_eq t ((speed (v:=v) h ht.1.le).prodMk (hasDerivAt_const t x)) rfl).deriv.trans_gt hj
    have hz:a.gap (g t,x)=0:=sub_eq_zero.mpr hx.fix
    have hw:=eventually_nhdsWithin_sign_eq_of_deriv_pos hd hz
    obtain ⟨u,hu,hN⟩:=((show ∀ᶠu in 𝓝[<] t,u∈Ioo p.A t from Ioo_mem_nhdsLT ht.1).and
      (hw.filter_mono nhdsWithin_le_nhds)).exists
    have hn:Δ (param (g u)) (a.mark (g u)) x<0:=sign_eq_neg_one_iff.mp (hN.trans (sign_neg (sub_neg.mpr hu.2)))
    have hi:=hF u ⟨hu.1.le,hu.2.le.trans ht.2⟩
    obtain ⟨m,z,hb⟩:=(hh u (Ioo_subset_Ico_self hu)).1
    have he:a.mark (g u)=m:=hb.toSun.upper_eq hb.pure hb.up hb.zero hi.dock.upper hi.dock.zero
    have hs:Duets.Span (param (g u)) (a.mark (g u)) L x:=fun y hy=>hi.dock.stem y ⟨hL.trans_le hy.1,hy.2.trans (k.free _ hx).le⟩
    have hP:0<Δ (param (g u)) (a.mark (g u)) L:=hi.glow
    rw [he] at hs hP hn
    exact hn.not_ge (shallow hb hs hxL hP).le
  have hu:=k.toGood.regular k.upper k.zero hg.ne k.safe hard k.top.lower
  exact Stays.limit (k.toGood.known k.upper k.zero hT.rig hu hg) hT

end Bluff

end Zephyr
end Chambers.Ascend.Dune
