import ZgladeRise261
import ZgladeWarm261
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
open Stream.Rill (shift shift_lim)
open Arch.Sap (Design Pole)

theorem step_rear (hv:0<v.2.1) (ht:0<t):Warmer (param v).flipped (param (step v t)).flipped:=by
  rw [step_eq]
  refine ⟨rfl,rfl,rfl,fun hy=>?_⟩
  apply add_lt_add
  · exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (neg_lt_neg (sub_lt_self _ ht)) hv) hy
  apply div_lt_div_of_pos_right _ (sq_pos_of_pos hv)
  simp only [Shelf.form]
  linarith only [mul_pos hv ht]

theorem step_front (h:Rig 2 true (param v)) (ha:(param v).θ<0) (ht:0<t)
    (hu:Pool (step v t) r) (hk:Foam (step v t) r) (he:Touch 2 true f (step v t)):
    Rig 2 true (param (step v t)):=by
  let w:=step v t
  let c:=param w
  have hh:w.2.2.2<0:=by unfold w;rw [step_eq];exact h.height
  have hv:¬Nonempty (Flight c):=Pool.cold (r:=r) (by simpa [c] using hu)
    (by simpa [c] using hk) (by simpa [c] using hh)
  have hl:¬Nonempty (Flight c.flipped):=by
    obtain ⟨m,z,h⟩:=h
    exact h.back_clear ha (step_rear h.pos ht)
  have hg:Good c:=hk.choose_spec.choose_spec.1.toGood
  exact hk.rig hh (fun e=>(hg.toSun.emits hg.pure e).elim hv hl) (hk.top hh he)

def Seed (f:Coeff) (u:Row):=Stays 2 true f (param u.1) ∧ ∃m,Edge (param u.1) m u.2

theorem seeds (h:Summit p) (hu:Touch 2 true f (codeP p)):∃ᶠu in 𝓝 (pt p 0),Seed f u:=by
  intro hn
  obtain ⟨r,hr,hj⟩:=prod_radius hn
  have hv:LargerSide (param (codeP p)):=by simpa using h.toSun.large h.angle
  obtain ⟨v,hv,hd,hl,ha⟩:=(hu.and_eventually (hj.and ((h.tiny hr).and (Shelf.valid hv (by simpa using h.away))))).exists
  obtain ⟨m,x,e⟩:=edge hv.1 ha.1.theta
  exact hd x (by rw [abs_of_pos e.edge.ray.pos];exact hl m x e) ⟨hv,m,e⟩

theorem shift_rig (h:Summit p):
    ∀ᶠz:Row×ℝ in 𝓝 (pt p 0,0),Seed f z.1→0<z.2→Touch 2 true f (step z.1.1 z.2)→
      Rig 2 true (param (step z.1.1 z.2)):=by
  obtain ⟨a⟩:=Arch.Sap.exists_design h.polar
  obtain ⟨V⟩:=h.polar.zeroTrace.sectionFlow
  obtain ⟨r,hr,hP⟩:=h.pool
  have hS:=Stream.Rill.Scene.visible (sceneP a) h.toGood h.pos
  have hg:=shift_lim d (pt p 0)
  have hU:∀ᶠu in 𝓝 (codeP p),Pool u r:=eventually_eventually_nhds.mpr hP
  have hf:∀ᶠu in 𝓝 (pt p 0),u.2<r:=continuousAt_snd.eventually_mem (Iio_mem_nhds hr)
  filter_upwards [gain a V h,continuousAt_fst.fst.eventually hS,
    hg.fst_nhds.eventually hS,hg.fst_nhds.eventually hU,continuousAt_fst.eventually hf]
      with z hD hS hW hP hR h₀ ht he
  obtain ⟨hv,m,e⟩:=h₀
  have hm:=e.toSun.upper_eq e.pure hS.1 hS.2.1 e.edge.pos e.edge.zero
  rw [hm] at e
  have hY:=hD ht e.edge.ray.pos (sub_eq_zero.mpr e.edge.fix)
  rw [shift_eq] at hY hW hP
  let u:=step z.1.1 z.2
  have hU:∀ᶠv in 𝓝 u,∃m,Pond (param v) m r:=hP
  obtain ⟨n,k⟩:=hU.self_of_nhds
  rw [k.toSun.upper_eq k.pure hW.1 hW.2.1 k.up k.zero] at k
  exact step_front hv.1 e.angle ht hP ⟨_,_,k,⟨e.edge.ray.pos,hR⟩,hY⟩ he

theorem push (h:Summit p) (hz:Touch 2 true f (codeP p)):
    ∀ᶠt in 𝓝[>] (0:ℝ),Touch 2 true f (step (codeP p) t):=by
  obtain ⟨r,hr,hR⟩:=prod_radius (shift_rig (f:=f) h)
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  let g:=fun u:Row=>step u.1 t
  have hc:Continuous g:=by unfold g step;fun_prop
  intro hn
  obtain ⟨u,hu,hv,hn⟩:=((seeds h hz).and_eventually (hR.and ((hc.continuousAt (x:=pt p 0)).eventually hn))).exists
  apply hn
  let k:=fun s=>step u.1 s
  have h₁:Continuous k:=by unfold k step;fun_prop
  have h₀:Stays 2 true f (param (k 0)):=by simp only [k,step,zero_smul,add_zero];exact hu.1
  exact follow h₀ (fun _ _=>h₁.continuousAt)
    (fun s hs=>hv s (by rw [abs_of_pos hs.1];exact hs.2.trans_lt ht.2) hu hs.1) t ⟨ht.1.le,le_rfl⟩
end Spring

end Chambers.Ascend.Dune.Glade
