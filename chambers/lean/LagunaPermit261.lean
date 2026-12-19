import LagunaCatch261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Laguna
variable {a:Sheet}{A:Matrix2}{P:Base}
def Alone (g:Coeff):=g∈U ∧ g∈Hopf.plus ∧ (field g).cycles.encard=1
def Permit (P:Base):=P.W∈closure {g|Alone g}
theorem permit_closed:IsClosed {P:Base|Permit P}:=isClosed_closure.preimage Base.contW
theorem count (hj:JoinedIn U f g) (ho:(field f).cycles.encard=1):(field g).cycles.encard=1:=by
  have he:=mk_eq_of_joined hj.joined_subtype
  have ht:(sphereOrbits f).encard=(sphereOrbits g).encard:=
    Capture.count_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp he) mem_connectedComponent
  rw [sphere_count_eq (nonneutral hj.source_mem),sphere_count_eq (nonneutral hj.target_mem),ho] at ht
  exact ht.symm
theorem Alone.sub (h:Alone g):{G | (field g).PeriodicOrbit G}.Subsingleton:=fun _ ha _ hb=>
  encard_le_one_iff_subsingleton.mp h.2.2.le
    (Return.orbit_isolated (nonneutral h.1) ha) (Return.orbit_isolated (nonneutral h.1) hb)
theorem Alone.map (h:Alone f) (hp:Pushes A 0 (s • f) g) (hd:0<determinant A) (hs:0<s):Alone g:=by
  have ha:=joined_scale h.1 hs
  have hj:=ha.trans (hp.joined hd ha.target_mem)
  have ht:tr g 0=s*tr f 0:=by simpa only [act_zero,add_zero,smul_tr] using (hp.eigenvalues 0).1
  exact ⟨hj.target_mem,⟨by simpa only [act_zero] using Lagoon.forward hp h.2.1.1,(mul_pos hs h.2.1.2).trans_eq ht.symm⟩,count hj h.2.2⟩
theorem permit_map (hh:∃ᶠ g in 𝓝 f,Alone g) (hp:Pushes A 0 (s • f) P.W)
    (hd:0<determinant A) (hs:0<s):Permit P:=by
  let L:=fun f:Coeff=>change A 0 (s • f)
  have hc:Continuous L:=change_cont continuous_const continuous_const (by fun_prop) (fun _=>hp.nonsingular)
  have hf:Tendsto L (𝓝 f) (𝓝 P.W):=(change_spec _ _ _ hp.nonsingular).unique hp ▸ hc.tendsto f
  apply mem_closure_iff_frequently.mpr
  exact hf.frequently (hh.mono fun g h=>h.map (change_spec _ _ _ hp.nonsingular) hd hs)
theorem permit (h:a.Coal f) (ho:(field f).cycles.encard=1):Permit a.helm.model:=by
  have hh:∃ᶠ g in 𝓝 (a.F 0),Alone g:=by
    refine (h.2.2.localClass.1.and_eventually h.2.1).mono ?_
    exact fun _ ⟨⟨hp,hr⟩,hh⟩=>⟨hr,hp,count (hh hp hr) ho⟩
  exact permit_map hh (Lagoon.inv_push h.1.push h.1.good.frequency.ne')
    (det_inv_pos h.1.live.direct) (inv_pos.mpr h.1.good.frequency)
theorem permitted (h:a.Plateau) (hh:∃ᶠ b in 𝓝 a,b.Coal f) (ho:(field f).cycles.encard=1):Permit a.helm.model:=
  permit_closed.mem_of_frequently_of_tendsto (hh.mono fun _ h=>permit h ho) h.cm.tendsto
theorem conflict {L:Deform} {Q:Base} (ha:Cut.Armored Q L P.W t K) (ht:0<t) (hg:Guard Q.W K)
    (hq:Cut.Sectorial Q) (hp:L.pushes P.W K) (hk:Guard k H) (he:Enters P.W k H)
    (hh:RadialPull P.W H) (hx:L.R p∈inner K) (hm:p∉inner H) (hr:0<spin P.W p):¬Permit P:=by
  intro hf
  have hz:Rotor P.W:=SecWeak.rotor ..
  have hd:Continuous (fun g:Coeff=>det g 0):=by unfold det;fun_prop
  have hs:Continuous (fun g:Coeff=>spin g p):=by unfold spin vel hom wedge;fun_prop
  have hx':∀ᶠ g in 𝓝 P.W,¬Alone g:=by
    filter_upwards [hz.near,hd.continuousAt.eventually_const_lt (Rich.seen P).det,hs.continuousAt.eventually_const_lt hr,
      ha.near hg,hp.near hg hz,he.near hk,hh.near hk hz] with g hrot hd hs ha hp he hh h
    have hrot:=hrot h.2.1.1
    have hfin:=Zeros.finite (regular_of_mem h.1) (simple_of_mem h.1)
    obtain ⟨G,hG,hi,_⟩:=hk.pull_orbit hrot he (hh hrot.base) h.2.1.2 hd hfin
    obtain ⟨J,hJ,ho⟩:=Deform.push_any hg hrot hk (ha.exits hg hq ht) (hp hrot.base) he hfin hx hm hs
    rw [←h.sub hG hJ] at ho
    obtain ⟨_,_,_,_,rfl⟩:=hG
    exact ho (mem_range_self 0) (hi (mem_range_self 0))
  exact mem_closure_iff_frequently.mp hf hx'
end Laguna
end Chambers.Sct.Inlet
