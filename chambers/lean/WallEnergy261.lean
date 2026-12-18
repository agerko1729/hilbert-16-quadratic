import WallSweep261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
variable (p:Params)
def val (x:ℝ):=x^4/4-(p.N+3)*x^3/3+(2*p.N+3+p.det0+p.M)*x^2/2-
  (p.N+1+p.det0+2*p.M)*x+p.M*Real.log x
def DD (x:ℝ):= -(p.c*p.N)*x^3/3+(2*p.c*p.N+2*p.c*p.det0-2*p.e+2*p.c*p.M)*x^2/2-
  (p.c*p.N+2*p.c*p.det0-2*p.e+4*p.c*p.M)*x+2*p.c*p.M*Real.log x
def energy:=p.val p.i-p.val p.j
theorem cancel:p.DD p.i-p.DD p.j=2*p.c*p.energy:=by
  unfold DD energy val e c W N i j
  ring
theorem zero_slope (x:ℝ) (hx:x=p.i ∨ x=p.j) (hn:x≠0):
    x^3-(p.N+3)*x^2+(2*p.N+3+p.det0+p.M)*x-(p.N+1+p.det0+2*p.M)+p.M/x=0:=by
  field_simp
  rcases hx with rfl|rfl <;> unfold N M det0 B i j <;> ring
variable {p}
theorem Track.dval (h:Track p) {x:ℝ→ℝ} {a:ℝ} (hx:HasDerivAt x a 0)
    (ht:x 0=p.i ∨ x 0=p.j):HasDerivAt (fun t=>(p.path t).val (x t)) (p.DD (x 0)) 0:=by
  have hn:x 0≠0:=ht.elim (fun e=>e.trans_ne h.center.ne') (fun e=>e.trans_ne h.other.ne')
  have hm:=Track.dM (p:=p)
  have he:=h.dd
  have hc:=h.dN
  have h₁:=(hx.pow 4).div_const 4
  have h₂:=((hc.add_const 3).mul (hx.pow 3)).div_const 3
  have h₃:=(((((hc.const_mul 2).add_const 3).add he).add hm).mul (hx.pow 2)).div_const 2
  have h₄:=(((hc.add_const 1).add he).add (hm.const_mul 2)).mul hx
  have h₅:=hm.mul (hx.log hn)
  apply ((((h₁.sub h₂).add h₃).sub h₄).add h₅).congr_deriv
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,path₀,DD]
  linear_combination a*(p.zero_slope _ ht hn)
theorem Track.energy_rate (h:Track p):HasDerivAt (fun t=>(p.path t).energy) (2*p.c*p.energy) 0:=by
  have hi:=h.dval p.path_i (.inl (by rw [path₀]))
  have hj:=h.dval p.path_j (.inr (by rw [path₀]))
  apply (hi.sub hj).congr_deriv
  rw [path₀,cancel]
theorem continuous_energy (hi:0<p.i) (hj:0<p.j):ContinuousAt energy p:=by
  have hi':=hi.ne'
  have hj':=hj.ne'
  unfold energy val det0 M N i j B k v b at *
  fun_prop (disch:=assumption)
end Chambers.Sct.Hold.Wall.Params