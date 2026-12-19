import ZephyrGlenLift261
import AscendDuneArchWind261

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

namespace Glen
open Stream.Rill
variable {t:ℝ} {i:Plane} {B:ℝ}
open Course (Lift pace Track)
open Bautin.Sky.Pull (edited)
variable {u:Flight p} {a' b':ℝ}
theorem make (h:Lift u) (hp:Sun c) (hq:c.q=p.q) (hx:∀y,0<y→h.load c x y<0):
    ∃v:Tent c,v.tangent=h.left x:=by
  obtain ⟨B,hB⟩:=h.bounded
  obtain ⟨h₁,h₂⟩:=Bautin.Sky.Pull.edit (g:=h.f) x u.tangent_bound u.end_high (fun _ hy=>(hB _ hy).1)
  obtain ⟨h₃,h₄⟩:=Bautin.Sky.Pull.edit (g:=h.g) x u.ratio_bound u.ratioTerm_high (fun _ hy=>(hB _ hy).2)
  have hk:p.k=c.k:=by unfold Params.k;rw [hq]
  have hs:=(u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.2.1
  exact ⟨⟨hp,Bautin.Sky.slope u.b,hk ▸ hs,h.left x,h.right x,fun hy=>h.rate x hy,
    h₁,h₃,h₂,h₄,fun _ hy=>sub_neg.mp (hx _ hy)⟩,rfl⟩

def dropTent (v:Tent p) (hx:x<0) (h:Sun (cool p x)):Tent (cool p x) where
  region:=h
  s:=v.s
  small:=v.small
  tangent:=v.tangent
  ratioTerm:=v.ratioTerm
  tangent_rate:=v.tangent_rate
  tangent_bound:=v.tangent_bound
  ratio_bound:=v.ratio_bound
  end_high:=v.end_high
  ratioTerm_high:=v.ratioTerm_high
  strict:=by
    intro y hy
    change _<v.ratioTerm y*Flight.run p (v.tangent y) y
    rw [show res (cool p x) (v.tangent y) y=res p (v.tangent y) y+x by simp [res,off,Bautin.Sky.dip,g,cool,Params.k];ring]
    exact (add_lt_of_neg_right _ hx).trans (v.strict _ hy)
theorem avoids (h:Air c) (hn:Nurture 1 true (codeP c))
    (u:Tent c) (hv:0<Flight.run c (u.tangent c.A) c.A) : False:=by
  have hr:=h.toGood.rest h.level
  have hh:Rest (param (codeP c)):=by simpa using hr
  obtain ⟨a,ha,hu,hz,_⟩:=Shelf.branch hh.left (b:=vertex (param (codeP c))) hh.pos hh.zero hh.positive
  rw [Shelf.recover] at ha
  have hf:0<u.span (a (codeP c)):=by
    rw [ha,u.span_run,←evalu,hr.zero,Prod.snd_zero,sub_zero]
    exact hv
  have hg:0<(a (codeP c)).2:=by rw [ha];exact h.pos
  have hm:∀ᶠ w in 𝓝 (codeP c),0<(a w).2 ∧ 0<u.span (a w):=
    (hu.continuousAt.snd.eventually_mem (Ioi_mem_nhds hg)).and
      (((u.span_cont _ hg).comp hu.continuousAt).eventually_mem (Ioi_mem_nhds hf))
  obtain ⟨d,hd,hh,he,hm⟩:=((Sheet.sign_freq true).and_eventually
    ((cool_reg c).eventually (hn.and (hz.and hm)))).exists
  have hu:side true (codeP (cool c d)).2.2.2:=by rwa [hr.cool_height]
  obtain ⟨m,z,hs⟩:=hh hu
  rw [Shelf.recover] at he hs
  have hh:=hs.toSun.upper_eq hs.pure hm.1 he hs.up hs.zero
  rw [←hh] at hm
  let w:=hs.toSun.bay hs.pure hs.up hs.zero
  let v:=dropTent u hd hs.toSun
  have hi:0<w.tent v:=by
    change 0<u.path m.2-m.1
    have hv:=hm.2
    rw [u.span_eq _ hs.up] at hv
    exact pos_of_mul_pos_left hv hs.up.le
  exact no_tent w hs.pure hs.rises v hi

theorem avoid {g:ℝ→Params} {d:Base} (h:Track g d a' t) {u:Flight (g t)} (l:Lift u) (hp:Sun (g t))
    (hr:0<b') (he:∀y,0<y → b'*(1+y)≤1*l.act d y)
    (hv:∀ᶠx in 𝓝[<] t,Air (g x) ∧ Nurture 1 true (codeP (g x))):False:=by
  let J:=fun x=>Flight.run (g x) (l.left (pace g d t x) (g x).A) (g x).A
  have hA:=h.A.continuousAt
  have hP:=hp.pos
  have hQ:=hp.left
  have hk:ContinuousAt J t:=by
    have hm:ContinuousAt (fun x=>l.left (pace g d t x) (g x).A) t:=
      ((u.tangent_rate hP).continuousAt.comp (f:=fun x=>(g x).A) hA).add
      (h.paceD.continuousAt.mul ((l.slope _ hP).continuousAt.comp (f:=fun x=>(g x).A) hA))
    have hq:ContinuousAt (fun x=>(g x).q) t:=h.code.fst.fst
    unfold J Flight.run off Bautin.Sky.dip Bautin.Sky.g
    fun_prop (disch:=positivity)
  have h₀:0<J t:=by simpa [J,Lift.left,edited] using u.run_pos hp.pos
  obtain ⟨x,⟨hh,hn⟩,hx,hk⟩:=(hv.and ((l.trend h (.inl rfl) hr he).and
    ((hk.eventually_mem (Ioi_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨w,hw⟩:=make l hh.toSun (h.q x) (fun y hy=>by linarith only [hx y hy])
  apply avoids hh hn w
  rw [hw];exact hk

end Glen

end Zephyr
end Chambers.Ascend.Dune
