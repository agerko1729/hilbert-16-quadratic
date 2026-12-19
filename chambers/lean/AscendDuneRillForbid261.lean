import AscendDuneRillLimit261
import AscendDuneRillCurrent261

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

variable {u v:Base} {i:Plane} {B:ℝ}
theorem nurture (h:Good p) (ht:0<p.θ) (hd:Ascend.Dip p m x y):Nurture 2 false (codeP p):=by
  have hv:Good (param (codeP p)):=by simpa
  have hC:ContinuousAt (fun w:Shelf.Site=>(param w).θ) (codeP p):=by
    have hq:0<(codeP p).1.1:=h.left
    have hk:0<1-(codeP p).1.1:=h.toSun.k_pos
    unfold Params.θ Params.k Shelf.form;fun_prop (disch:=positivity)
  filter_upwards [hv.near,Arch.dip_stays hv (m:=m) (L:=x) (R:=y) (by simpa),
    hC.eventually_mem (Ioi_mem_nhds (by simpa using ht))] with w hw hW ht hr
  obtain ⟨a,ha⟩:=hW
  rw [←Shelf.height_form,←height_eq hw.range] at hr
  exact SignTest.rig ⟨hw,ht,hw.heat ha.hy ha.he hr,_,_,ha⟩
theorem grow_up (h:Touch 2 false f (codeP p)) (hg:Good p) (ht:0<p.θ) (hd:Ascend.Dip p m x y):
    ∃t a r,0<t∧Pin f (cool p t) a r:=by
  obtain ⟨t,h₁,h₂⟩:=((Sheet.sign_freq false).and_eventually ((cool_reg p).eventually (h.nursed (nurture hg ht hd)))).exists
  have h₃:0<(codeP (cool p t)).2.2.2:=by
    have hv:0≤(codeP p).2.2.2:=h.nonneg
    change 0≤p.j-Ascend.ceiling p p.A p.e at hv
    change 0<p.j+t-Ascend.ceiling p p.A p.e
    change 0<t at h₁
    linarith only [h₁,hv]
  have h₄:=h₂ h₃
  rw [Shelf.recover] at h₄
  obtain ⟨a,b,k⟩:=h₄.1
  obtain ⟨v,m,x,hv,hk⟩:=rise k ht h₄.2
  refine ⟨t+v,m,x,add_pos h₁ hv,?_⟩
  simpa only [cool,add_assoc] using hk

def better (p:Params) (B:ℝ) (v:Base):=v.1∈zone p ∧v.2.1≤B∧
    (distA p v<distA p (read p)∨(distA p v=distA p (read p)∧v.2.1<total p))

theorem Least.forbid (h:Least f c i B u) (hv:better (body c u) B v)
    (hg:Good (body c v)) (hw:Guard (body c v) i)
    (hd:Ascend.Dip (body c v) m x y) (hr:Touch 2 false f (codeP (body c v))):False:=by
  let p:=body c v
  obtain ⟨t,a,r,ht,hp⟩:=grow_up hr hg h.angle hd
  let z:=read (cool p t)
  have h₀:body c z=cool p t:=body_read hp.toSun
  have hz:z=(v.1,v.2.1,v.2.2+t):=by
    unfold z;rw [ray_val hg.toSun,b_val hg.toSun,h_val hg.toSun];rfl
  have he:z∈pool f c i B:=by
    have hI:u.1∈uIcc c.A (stop c):=h.bound.1
    refine ⟨?_,by rw [hz];exact hv.2.1,?_⟩
    · rw [hz];exact uIcc_subset_uIcc hI right_mem_uIcc hv.1
    rw [h₀];exact ⟨hw.more ht.le,a,r,hp⟩
  have hb:=h.scope _ he
  rcases hv.2.2 with hf|⟨hf,hb'⟩
  · rw [hz] at hb;exact hf.not_ge hb
  have hh:distA c z=distA c u:=by rw [hz];exact hf
  have he:=h.slope _ he hh
  rw [hz] at he
  rw [b_val h.good.toSun] at hb'
  exact hb'.not_ge he

end Stream.Rill
end Chambers.Ascend.Dune
