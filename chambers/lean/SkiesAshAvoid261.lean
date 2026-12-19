import SkiesAshPress261
import SkiesAshSprout261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

namespace March
variable {a:ℝ}

open Bautin.Sky (Flight)
open Bautin.Sky.Pull (Rm RV QV recoil)
open Bautin.Sky.Press (V shape rock rim_bound rim_D stroke levy)
open Dune.Course (Lift signal)
open Larch.Dent (swell arc)

variable {r M:ℝ}
theorem prior {F:ℝ→ℝ} {d:ℝ} (h:HasDerivAt F (-d) a) (hr:0<r) (M:ℝ):
    ∀ᶠt in 𝓝[<] a,0<F t-F a-(a-t)*d+(a-t)*r-(a-t)^2*M:=by
  have hk:HasDerivAt (fun t=>-(F t-F a-(a-t)*d+(a-t)*r-(a-t)^2*M)) r a:=by
    have ht:=(hasDerivAt_id' a).const_sub a
    apply (((((h.sub_const _).fun_sub (ht.mul_const d)).fun_add (ht.mul_const r)).fun_sub ((ht.pow 2).mul_const M)).neg).congr_deriv
    simp
  simpa only [neg_lt_zero] using Dune.Course.precedes hk hr (by simp)
theorem lower_before (h:Clear v p) (ha:a∈Icc p.A (top p)) (hr:0<r) (M:ℝ):
    ∀ᶠt in 𝓝[<] a,lower (walk p a) (walk p t) (jet p a) (loss p a) r M (a-t):=by
  filter_upwards [prior (C_D h.tree ha.1) hr 0,prior (jet_e h ha) hr 0,prior (jet_j h ha) hr M] with t hc he hj
  simp only [mul_zero,sub_zero] at hc he
  exact ⟨hc,he,hj⟩
theorem lower_open {g:Params} {e:ℝ} {d:Base} (h:lower p g d e r M x):
    ∀ᶠ z in 𝓝 (code g),lower p (form z) d e r M x:=by
  have hc:Continuous (fun z:Patch=>(form z).C-p.C-x*e+x*r):=by unfold Basin.form;fun_prop
  have he:Continuous (fun z:Patch=>(form z).e-p.e-x*d.2.1+x*r):=by unfold Basin.form;fun_prop
  have hj:Continuous (fun z:Patch=>(form z).j-p.j-x*d.2.2+x*r-x^2*M):=by unfold Basin.form;fun_prop
  exact ((hc.continuousAt (x:=code g)).eventually_const_lt h.1).and (((he.continuousAt (x:=code g)).eventually_const_lt h.2.1).and
    ((hj.continuousAt (x:=code g)).eventually_const_lt h.2.2))
theorem follows (h:Clear v p) (ha:a∈Icc p.A (top p)) (u:Flight (walk p a)) (l:Lift u):
    ∀ᶠt in 𝓝 a,0<Flight.run (walk p t) (l.left (a-t) t) t:=by
  have hk:=h.tree.pos.trans_le ha.1
  have hp:=h.tree.left
  have hc:ContinuousAt (fun t=>Flight.run (walk p t) (l.left (a-t) t) t) a:=by
    have hu:ContinuousAt (fun t=>l.left (a-t) t) a:=
      (u.tangent_rate hk).continuousAt.add ((continuousAt_const.sub continuousAt_id).mul (l.slope _ hk).continuousAt)
    simp only [Flight.run,Bautin.Sky.off,Bautin.Sky.dip,Bautin.Sky.g,show ∀t,(walk p t).A=t from fun _=>rfl,show ∀t,(walk p t).q=p.q from fun _=>rfl]
    fun_prop (disch:=positivity)
  exact hc.eventually_const_lt (by simpa [Lift.left,Bautin.Sky.Pull.edited] using u.run_pos hk)
theorem precludes {c:Params} {u:Flight p} (l:Lift u) (hv:Sap v c) (hg:c.q=p.q)
    (hu:∀y,0<y→0<l.load c x y) (hj:0<Flight.run c (l.left x c.A) c.A):False:=by
  obtain ⟨z,hz⟩:=l.lee hv.tree.toRest.toSun hg hu
  let b:=hv.tree.bay hv.toGrove.opens
  apply Dune.no_lee b (hv.tree.finite hv.toGrove.opens) hv.trunk z
  apply pos_of_mul_pos_left _ hv.tree.pos.le
  change 0<(z.path (vertex c).2-(vertex c).1)*(vertex c).2
  rw [←z.span_eq _ hv.tree.pos,z.span_run,←evalu,b.zero,Prod.snd_zero,sub_zero,hz]
  exact hj
theorem push_run (p:Params) (s m y:ℝ):Flight.run (push p s) m y=Flight.run p m y:=rfl
theorem lost {g:Params} {u:Flight p} (l:Lift u) {d:Base} {e:ℝ}
    (hM:∀(c:Params)(x:ℝ),c.q=p.q→c.A=p.A+x*d.1→0<x→lower p c d e r M x→∀y,0<y→0<l.load c x y)
    (hh:Clear v g) (hd:lower p g d e r M x) (hx:0<x) (hq:g.q=p.q) (hy:g.A=p.A+x*d.1)
    (hj:0<Flight.run g (l.left x g.A) g.A):False:=by
  obtain ⟨s,hv,hc⟩:=((plump hh).and ((push_lim hh.tree).eventually (lower_open hd))).exists
  apply precludes l hv hq (hM (push g s) x hq hy hx hc)
  rw [push_run]
  exact hj
theorem exclusion {c:ℝ→Params} {d:Base} {e:ℝ} {u:Flight p} (l:Lift u)
    (he:∀ᶠt in 𝓝[<] a,∃w,Clear w (c t))
    (hr:∀y,0<y → r*size y≤e*y^2+l.act d y)
    (hl:∀M,∀ᶠt in 𝓝[<] a,lower p (c t) d e r M (a-t))
    (hu:∀ᶠt in 𝓝 a,0<Flight.run (c t) (l.left (a-t) (c t).A) (c t).A)
    (hk:∀t,(c t).q=p.q) (hj:∀t,(c t).A=p.A+(a-t)*d.1):False:=by
  obtain ⟨M,hM⟩:=points l _ r hr
  have hf:∀ᶠt in 𝓝[<] a,False:=by
    filter_upwards [he,hl M,hu.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hh hd hp ht
    obtain ⟨w,hh⟩:=hh
    exact lost l hM hh hd (sub_pos.mpr ht) (hk t) (hj t) hp
  exact hf.exists.choose_spec
theorem walkA (p:Params) (t:ℝ):(walk p t).A=t:=rfl
theorem walkq (p:Params) (t:ℝ):(walk p t).q=p.q:=rfl
theorem jet1 (p:Params) (t:ℝ):(jet p t).1= -1:=rfl
theorem avoids (h:Clear v p) (ha:a∈Icc p.A (top p))
    (he:∀ᶠt in 𝓝[<] a,∃w,Clear w (walk p t)):¬Nonempty (Flight (walk p a)):=by
  rintro ⟨u⟩
  obtain ⟨l,r,hr,hg⟩:=apply_press h ha u
  refine exclusion (p:=walk p a) (c:=walk p) (a:=a) (d:=jet p a) (e:=loss p a) l he hg (lower_before h ha hr) ?_ ?_ ?_
  · simp only [walkA];exact follows h ha u l
  · intro t;rw [walkq,walkq]
  intro t;rw [walkA,walkA,jet1];ring
end March
end Chambers.Skies.Median.Haven.Ash