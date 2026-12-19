import InletResidual261

/-! A continuous coefficient path suffices.
    No continuous choice of the three roots is required. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
structure Vector where
  b:ℝ
  c:ℝ
  d:ℝ
namespace Vector
variable (V:Vector) (a:Sheet)
def drift:Coeff:=![0,0,-V.d,0,V.b,V.c,0,0,0,0,0,0]
def path (t r:ℝ):Coeff:=a.F t+r • V.drift
def Fits (r:ℝ) (z:Sheet):=z.Valid ∧ z.Split ∧ z.q=a.q ∧ z.B=a.B+r*V.b ∧ z.C=a.C+r*V.c ∧ z.Δ=a.Δ+r*V.d
def track (x:ℝ):=(1-x)*(V.b*x+V.c)-V.d*x
theorem curve (t:ℝ):Continuous (V.path a t):=by unfold path;fun_prop
theorem zero (t r:ℝ):vel (V.path a t r) 0=0:=by simp [path,drift,Sheet.F,vel,hom]
theorem initial (t:ℝ):V.path a t 0=a.F t:=by simp [path]
theorem drifted (t r v:ℝ):V.path a t r+v • V.drift=V.path a t (r+v):=by simp [path,add_smul,add_assoc]
theorem sample (x r:ℝ):Rectangle.residual a.q (a.B+r*V.b) (a.C+r*V.c) (a.Δ+r*V.d) x=
    Rectangle.residual a.q a.B a.C a.Δ x+r*V.track x:=by unfold Rectangle.residual track;ring
variable {a} {z:Sheet} {r:ℝ}
theorem base (ha:a.Valid) (hs:a.Split):V.Fits a 0 a:=by simp [Fits,ha,hs]
variable {V}
theorem Fits.field (h:V.Fits a r z) (t:ℝ):z.F t=V.path a t r:=by
  obtain ⟨_,_,hq,hb,hc,hd⟩:=h
  funext i;fin_cases i <;>simp [path,drift,Sheet.F,hq,hb,hc,hd]<;>ring
theorem Fits.support (h:V.Fits a r z) (ht:0<t) (hw:t^2<4*(a.Δ+r*V.d))
    (hh:∃y,Hit.Down (V.path a t r) y):z.Supported:=by
  rw [←h.field] at hh
  rw [←h.2.2.2.2.2,←h.1.radius] at hw
  have hc:t<z.cap:=by nlinarith only [hw,h.1.size]
  exact h.1.from_seen h.2.1.2.2 ((Hit.seen _ ⟨ht,hc⟩).mpr hh)
theorem Fits.carry (h:a.Carries f) (hs:a.Split) (hr:0<r)
    (hv:∀u∈Ioc 0 r,∃z,V.Fits a u z ∧ z.Supported):∃z,V.Fits a r z ∧ z.Carries f:=by
  let W:=Icc (0:ℝ) r
  have e:∀u:W,∃z,V.Fits a u z ∧ z.Supported ∧ (u.val=0 → z=a):=by
    intro u
    rcases u.2.1.eq_or_lt with he|he
    · rw [←he]; exact ⟨a,V.base h.choose hs,⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1⟩,fun _=>rfl⟩
    obtain ⟨z,hz,hi⟩:=hv u ⟨he,u.2.2⟩
    exact ⟨z,hz,hi,fun h=>(he.ne' h).elim⟩
  choose k hk hi he using e
  let φ:=fun u:W=>(hk u).1.route
  have hh:Route.Varies φ:=by
    intro u t ht
    have cF:Continuous (fun u:W=>(φ u).F t):=by
      have hj:(fun u:W=>(φ u).F t)=(V.path a t ∘ Subtype.val):=funext fun u=>(hk u).field t
      rw [hj];exact (V.curve a t).comp continuous_subtype_val
    have hc:Continuous (fun u:W=>(φ u).top):=by
      have hj:(fun u:W=>(φ u).top)=(fun u:W=>Real.sqrt (4*(a.Δ+u.val*V.d))):=by
        funext u;change (k u).cap=_;rw [Sheet.cap,(hk u).2.2.2.2.2]
      rw [hj];fun_prop
    exact ⟨(hc.continuousAt.eventually_const_lt ht.2).mono fun _ hv=>⟨ht.1,hv⟩,cF.continuousAt⟩
  let x:W:=⟨0,le_rfl,hr.le⟩
  let y:W:=⟨r,hr.le,le_rfl⟩
  have h₁:(k x).Carries f:=by rwa [he x rfl]
  let :PreconnectedSpace W:=Subtype.preconnectedSpace isPreconnected_Icc
  have h₂:∀u∈(univ:Set W),(φ u).Works:=fun u _=>(hi u).choose_spec
  exact ⟨_,hk y,⟨(hk y).1,Route.Chooses.transfer (φ:=φ) h₁.choose_spec hh isPreconnected_univ h₂ (mem_univ x) (mem_univ y)⟩⟩
end Vector
end Chambers.Sct.Inlet
