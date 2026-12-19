import LagoonBranch261
import LagoonWinter261
import InletNormal261

/-! A positive radial bias at a weak marked point remains
    in the reciprocal chart after a linear change and a clock change. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet)
def brighten (s:ℝ):=2*s/(1-s)
def halo (s:ℝ):=Rectangle.R a.q ((a.B-2*s)/(1-s)) (a.C/(1-s)^2) ((a.Δ+s^2)/(1-s)^2) (brighten s)
theorem halo_tends:Tendsto a.halo (𝓝[>] (0:ℝ)) (𝓝 (a.F 0)):=by
  have h:ContinuousAt a.halo 0:=by
    apply continuousAt_pi.mpr
    intro i;fin_cases i <;> simp [halo,brighten,Rectangle.R] <;>fun_prop (disch:=norm_num)
  have he:a.halo 0=a.F 0:=by simp [halo,brighten,Rectangle.R,F]
  exact he ▸ h.tendsto.mono_left nhdsWithin_le_nhds
theorem halo_push (hs:s<1):Pushes (Rectangle.M (1/(1-s)) 1) 0 ((1/(1-s)) • Wheel.bias (a.F 0) s) (a.halo s):=by
  have hp:=sub_pos.mpr hs
  apply Binest.push_vel (Rectangle.direct (one_div_pos.mpr hp) one_pos).ne'
  intro p
  ext <;> simp [act,Rectangle.M,halo,brighten,Rectangle.R,Wheel.bias,F,vel,hom] <;>field_simp <;>ring
variable {a}
theorem Falling.thinner (hh:a.Falling 0) (v:a.Valid) (i:a.Inner):Lagoon.Thin (a.F 0):=by
  obtain ⟨L,hL,hm⟩:=Rectangle.match_near (t:=0) v
  have hv:=hL.comp a.halo_tends
  have ht:Tendsto brighten (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have hc:ContinuousAt brighten 0:=by unfold brighten;fun_prop (disch:=norm_num)
    simpa only [show brighten 0=0 by simp [brighten]] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have hr:=hv.prodMk_nhds ht
  have hi:Continuous (fun z:Steps=>4*z.1.Δ-z.2^2):=by fun_prop
  have h0:0<4*a.Δ-(0:ℝ)^2:=by linarith only [v.pos]
  have hb:Tendsto (Wheel.bias (a.F 0)) (𝓝[>] (0:ℝ)) (𝓝 (a.F 0)):=by simpa only [one_mul] using bias_limit (a.F 0) 1
  filter_upwards [show ∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos,
    a.halo_tends.eventually hm,hv.eventually (valid_near v),hv.eventually i.near,hr.eventually hh.near,
    (hi.tendsto (a,0) |>.comp hr).eventually_const_lt h0,
    hb.eventually (Zeros.leading_persists (v.hl 0)),hb.eventually (Zeros.simple_persists (v.hl 0) (v.simple 0)),
    hb.eventually (nearby (v.hl 0) (v.simple 0) (v.hp 0))] with s hs he hg hi hh ht h₁ h₂ h₃
  refine ⟨h₁.1,h₂,h₃.2,?_⟩
  have hp:=sub_pos.mpr hs.2
  have hw:noPair (a.halo s):=by
    rw [←he _ _ _ _ _ rfl]
    exact hh.thin hg hi (hg.ins (div_pos (mul_pos two_pos hs.1) hp) (sub_pos.mp ht))
  have ha:=noPair_pull (a.halo_push hs.2).conjugacy (by change act _ 0+0=0;simp [act_zero]) hw
  have hk:=noPair_pull (clockChange _ _ (one_div_pos.mpr hp).ne') rfl ha
  intro hf;exact hf.self_of_nhds (by simpa only [tilt_base] using hk)
theorem Falling.clean (hh:a.Falling 0) (v:a.Valid) (i:a.Inner) (hs:a.sign<0):Hopf.Clean (a.F 0) 0:=
  (hh.thinner v i).clean (v.harbor i.1) (a.mark 0).2.1 (v.attracts hs)
end Sheet
end Chambers.Sct.Inlet
