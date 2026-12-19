import InletRead261
import InletSheet261

/-! Local inversion of the simple-pole chart in a moving rectangle. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Rectangle
variable {q b c d u v w:ℝ}
private theorem vanish (h₁:u<v) (h₂:v<w)
    (hu:(1-u)*(b*u+c)-d*u=0) (hv:(1-v)*(b*v+c)-d*v=0) (hw:(1-w)*(b*w+c)-d*w=0):
    b=0 ∧ c=0 ∧ d=0:=by
  have sec (x y:ℝ) (h:x<y) (hx:(1-x)*(b*x+c)-d*x=0) (hy:(1-y)*(b*y+c)-d*y=0):b*(1-x-y)-c-d=0:=by
    have he:(x-y)*(b*(1-x-y)-c-d)=0:=by linear_combination hx - hy
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h.ne)
  have ha:=sec _ _ h₁ hu hv
  have hb:=sec _ _ h₂ hv hw
  have he:b*(w-u)=0:=by linarith only [ha,hb]
  have hq: b=0:=(mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (h₁.trans h₂).ne')
  have hr:c=0:=by rw [hq] at ha hu;linear_combination hu - u*ha
  exact ⟨hq,hr,by rw [hq,hr] at ha;linarith only [ha]⟩
theorem recover {a:Sheet} (hx:a.u<a.v) (hy:a.v<a.w)
    (ha:Pole (R a.q b c d t) a.u) (hb:Pole (R a.q b c d t) a.v) (hc:Pole (R a.q b c d t) a.w):
    a.F t=R a.q b c d t:=by
  have hd:=vanish hx hy (difference a (by simp [Sheet.poles]) ha)
    (difference a (by simp [Sheet.poles]) hb) (difference a (by simp [Sheet.poles]) hc)
  simp only [sub_eq_zero] at hd
  rw [hd.1,hd.2.1,hd.2.2];rfl
theorem match_near {a:Sheet} (h:a.Valid):∃ L:Coeff→Sheet,Tendsto L (𝓝 (a.F t)) (𝓝 a) ∧
    ∀ᶠ g in 𝓝 (a.F t),∀q b c d s,g=R q b c d s → (L g).F s=g:=by
  have aux (x:ℝ) (hx:x∈a.poles) (hn:x≠0) (ho:x≠1):∃H:Coeff→ℝ,Tendsto H (𝓝 (a.F t)) (𝓝 x) ∧
      ∀ᶠ g in 𝓝 (a.F t),∀q b c d s,g=R q b c d s → Pole g (H g):=by
    have hz:vel (a.F t) (Sheet.point x)=0:=by rw [a.at_point _ hn,(a.prod_eq _).mpr hx,mul_zero,zero_div];rfl
    obtain ⟨r,hr⟩:=Zeros.branch_exists hz (h.simple _ _ hz)
    let H:=fun f:Coeff=>1-(r f).1
    have he:H (a.F t)=x:=by unfold H;rw [hr.start];simp [Sheet.point]
    have hc:ContinuousAt H (a.F t):=continuousAt_const.sub hr.continuous.fst
    refine ⟨H,he ▸ hc.tendsto,?_⟩
    filter_upwards [hr.solves,hc.eventually_ne (he.trans_ne ho)] with g hg he q b c d s eq
    subst g
    exact (station hg (fun hh=>he (by unfold H;rw [hh];simp))).1
  obtain ⟨U,hU,hu⟩:=aux _ (by simp [Sheet.poles]) h.unz.1 h.one.1
  obtain ⟨V,hV,hv⟩:=aux _ (by simp [Sheet.poles]) h.unz.2.1 h.one.2.1
  obtain ⟨W,hW,hw⟩:=aux _ (by simp [Sheet.poles]) h.unz.2.2 h.one.2.2
  let L:=fun g:Coeff=>((g 3,U g),(V g,W g))
  have hc:Tendsto L (𝓝 (a.F t)) (𝓝 a):=(((continuous_apply 3).tendsto _).prodMk_nhds hU).prodMk_nhds (hV.prodMk_nhds hW)
  refine ⟨L,hc,?_⟩
  filter_upwards [hu,hv,hw,hc.eventually (Sheet.valid_near h)] with g hu hv hw hi q b c d s he
  subst g
  exact recover hi.sorted.1 hi.sorted.2.1 (hu _ _ _ _ _ rfl) (hv _ _ _ _ _ rfl) (hw _ _ _ _ _ rfl)
end Rectangle
end Chambers.Sct.Inlet
