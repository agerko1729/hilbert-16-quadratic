import HoldLevel261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Chambers.Affine Wheel Twin
open Node.Elliptic (Usable)
variable {a:Pair} {v:Plane}
def ratio (a:Pair) (v:Plane):=v.1/a.v
def lever (a:Pair) (v:Plane):=a.g-v.2+ratio a v*(a.β+v.1)
def tweak (a:Pair) (v:Plane):Pair :=
  ⟨lever a v,a.v,a.ρ,-ratio a v+(a.g*a.μ-ratio a v*(a.c+v.2))/lever a v,
    a.β+3*v.1,a.v*(ratio a v)^2+(a.β+v.1)*ratio a v+a.c+v.2⟩
theorem untweak (ha:a.Good):tweak a 0=a:=by simp [tweak,lever,ratio,ha.1.ne']
theorem cmu (ha:a.Good):ContinuousAt (fun v=> (tweak a v).μ) 0:=by
  have he:lever a 0≠0:=by simpa [lever,ratio] using ha.1.ne'
  have hh:Continuous (lever a):=by unfold lever ratio;fun_prop
  change ContinuousAt (fun v=> -ratio a v+(a.g*a.μ-ratio a v*(a.c+v.2))/lever a v) 0
  unfold ratio;fun_prop (disch:=assumption)
theorem tweak_good (ha:a.Good) (hb:a.β<0) (hc:a.quantity<0) :
    ∀ᶠ v in 𝓝 0,(tweak a v).Good ∧ (tweak a v).β<0 ∧ (tweak a v).quantity<0:=by
  have cg:Continuous (fun v=>(tweak a v).g):=by unfold tweak lever ratio;fun_prop
  have cb:Continuous (fun v=>(tweak a v).β):=by unfold tweak;fun_prop
  have cm:=cmu ha
  have ct:Continuous (fun v=>(tweak a v).c):=by unfold tweak ratio;fun_prop
  have cc:ContinuousAt (fun v=>(tweak a v).criterion) 0:=by
    change ContinuousAt (fun v=> -(tweak a v).β*((tweak a v).g*(1-a.ρ)+2*(tweak a v).c)*(1-a.ρ)+
      4*a.v*(tweak a v).μ*(2*(tweak a v).c-(tweak a v).g)) 0
    fun_prop
  filter_upwards [cg.continuousAt.eventually_const_lt (show 0<(tweak a 0).g by rw [untweak ha];exact ha.1),
    cb.continuousAt.eventually_lt_const (show (tweak a 0).β<0 by rw [untweak ha];exact hb),
    cc.eventually_lt_const (show (tweak a 0).criterion<0 by rw [untweak ha];exact (Pair.negative_iff ha).mpr hc)] with v h₁ h₂ h₃
  have hd:(tweak a v).Good:=⟨h₁,ha.2⟩
  exact ⟨hd,h₂,(Pair.negative_iff hd).mp h₃⟩
def tuned (a:Pair) (e:ℝ) (v:Plane):=(tweak a v).form e
theorem ctuned (ha:a.Good) (e:ℝ) : Tendsto (tuned a e) (𝓝 0) (𝓝 (a.form e)):=by
  have he:tuned a e 0=a.form e:=by rw [tuned,untweak ha]
  rw [←he]
  have hm:=cmu ha
  have hg:Continuous (fun v=>(tweak a v).g):=by unfold tweak lever ratio;fun_prop
  have hb:Continuous (fun v=>(tweak a v).β):=by unfold tweak;fun_prop
  have hc:Continuous (fun v=>(tweak a v).c):=by unfold tweak ratio;fun_prop
  change ContinuousAt (tuned a e) 0
  apply continuousAt_pi.mpr
  intro i
  have hρ(v): (tweak a v).ρ=a.ρ:=rfl
  have hv(v): (tweak a v).v=a.v:=rfl
  have hc' := hc.continuousAt (x:=0)
  fin_cases i <;>simp [tuned,Pair.form,hρ,hv] <;>fun_prop
theorem tweak_ok (ha:a.Good) (hg:(tweak a v).Good) (e t:ℝ)
    (hu:Usable (Wheel.tilt (a.form t) v)):Usable (tuned a e v):=by
  let M:Matrix2:=((1,0),(ratio a v,1))
  have hm:0<determinant M:=by simp [M,determinant,wedge]
  have hj:=change_spec M 0 (tuned a e v) hm.ne'
  apply Usable.pull _ hj hm
  apply hu.leading
  intro y
  rw [←act_inv M y hm.ne',hj.boundary]
  generalize act (inv M) y=x
  have hv:ratio a v*a.v=v.1:=div_mul_cancel₀ _ ha.2.1.ne'
  have hg':lever a v≠0:=hg.1.ne'
  have hk:lever a v*(tweak a v).μ= -(lever a v)*ratio a v+a.g*a.μ-ratio a v*(a.c+v.2):=by
    unfold tweak;dsimp only;field_simp;ring
  have hc:(tweak a v).g=lever a v:=rfl
  ext <;> simp [tuned,Pair.form,M,hom,act,Wheel.tilt,hc,hk]
  all_goals simp only [tweak,lever];rw [←hv];ring
end Chambers.Sct.Hold