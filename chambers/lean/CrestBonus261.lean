import CrestOperator261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
namespace Transfer
variable {U:Plane→ℝ} {α:ℝ}
variable {W:Plane→ℝ}

theorem op_sum (hu:DifferentiableAt ℝ U x) (hw:DifferentiableAt ℝ W x) (a:ℝ):
    op f (fun z=>U z+a*W z) x=op f U x+a*op f W x:=by
  have hg:=hu.hasFDerivAt.add (hw.hasFDerivAt.const_mul a)
  unfold op
  rw [show fderiv ℝ (fun z=>U z+a*W z) x=fderiv ℝ U x+a • fderiv ℝ W x from hg.fderiv]
  simp;ring

def noise (f:Coeff) (u a:ℝ) (x:Plane):=(u-x.2)^2*(x.2-a)*(vel f x).2
def gain (f:Coeff) (u a:ℝ) (x:Plane):=(u-x.2-2*(x.2-a))*(vel f x).2^2+
  (u-x.2)*(x.2-a)*((act (jac f x) (vel f x)).2-tr f x*(vel f x).2)
theorem noise_reg (f:Coeff) (u a:ℝ):ContDiff ℝ 2 (noise f u a):=by unfold noise vel hom;fun_prop
theorem gain_cont (f:Coeff) (u a:ℝ):Continuous (gain f u a):=by unfold gain act jac tr vel hom;fun_prop
theorem gain_eq (f:Coeff) (u a:ℝ) (x:Plane):op f (noise f u a) x=(u-x.2)*gain f u a x:=by
  let z:=fun t:ℝ=>x+t • vel f x
  have he:z 0=x:=by simp [z]
  have hd:HasDerivAt z (vel f x) 0:=by simpa [z] using! ((hasDerivAt_id (0:ℝ)).smul_const (vel f x)).const_add x
  have hy:HasDerivAt (fun t=>(z t).2) (vel f x).2 0:=hd.snd
  have hv:=Binest.vel_rate f hd
  rw [he] at hv
  have hh:HasDerivAt (fun t=>(vel f (z t)).2) (act (jac f x) (vel f x)).2 0:=hv.snd
  have h: DifferentiableAt ℝ (noise f u a) x:=(noise_reg ..).contDiffAt.differentiableAt (by norm_num)
  have hr:=h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd he.symm
  have hw:=hr.unique ((((hy.const_sub u).fun_pow 2).fun_mul (hy.sub_const a)).fun_mul hh)
  rw [op,hw];simp [gain,noise,he];ring
theorem boost_positive {G:Set Plane} (hG:IsCompact G)
    (h:∀x∈G,ContinuousAt U x ∧ 0≤U x ∧ (U x=0→0<W x)) (hc:Continuous W):
    ∃ t>0,∀x∈G,0<U x+t*W x:=by
  have ht:∀ᶠ t:ℝ in 𝓝 0,∀x∈G,x∈G → 0<t → 0<U x+t*W x:=by
    apply hG.eventually_forall_of_forall_eventually
    intro x hx
    rcases (h x hx).2.1.eq_or_lt with he|he
    · have hk:∀ᶠ v:ℝ×Plane in 𝓝 (0,x),0<W v.2:=
        (hc.comp continuous_snd).continuousAt.eventually_const_lt ((h x hx).2.2 he.symm)
      filter_upwards [hk] with v hv hg hz
      exact add_pos_of_nonneg_of_pos (h _ hg).2.1 (mul_pos hz hv)
    have ha:ContinuousAt (fun v:ℝ×Plane=>U v.2+v.1*W v.2) (0,x):=
      ((h x hx).1.comp_of_eq continuousAt_snd rfl).add (continuousAt_fst.mul (hc.comp continuous_snd).continuousAt)
    exact (ha.eventually_const_lt (by simpa using he)).mono fun _ he _ _=>he
  obtain ⟨t,ht,h'⟩:=((show ∀ᶠ t:ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and
    (ht.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,ht,fun x hx=>h' x hx hx ht⟩
end Transfer
end Chambers.Crest