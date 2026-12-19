import AscendValeInduction261
import AscendRimInward261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}


open Bautin.Sky (off)
open Bautin.Sky.Press (Gains V stroke bill inward)
open FourCycles.Variation (κ)
variable {a : Patch → Plane} {F : Patch × ℝ → Patch} {d : Base} {J I c : ℝ}

theorem gain_near (h : Area p) (hg : Gains p d) :
    ∀ᶠ w in 𝓝 (code p,d),Gains (form w.1) w.2 := by
  let x := (code p,d)
  have ha : 0<x.1.2.1 := h.pos
  have hb : 1+2*x.1.1.1≠0 := h.bank.ne'
  have hr : ContinuousAt (fun w : Patch × Base => V (form w.1)) x := by
    simp only [V,FourCycles.Variation.b₀,FourCycles.Variation.lam,Params.direction,Params.k,Params.t,form]
    fun_prop (disch:=positivity)
  have ho : ContinuousAt (fun w : Patch × Base => off (form w.1)) x := by
    simp only [off,form];fun_prop
  have hc : ContinuousAt (fun w : Patch × Base => κ (form w.1)) x := by
    simp only [κ,Params.R,Params.xNull_eq,Params.t,form];fun_prop (disch:=positivity)
  have he : ContinuousAt (fun w : Patch × Base => stroke (form w.1) w.2) x :=
    continuousAt_snd.fst.div hr.fst (Bautin.Sky.Press.stem h).ne
  have hh : ContinuousAt (fun w : Patch × Base => bill (form w.1) w.2) x :=
    (he.mul hc).abs.div ho (Bautin.Sky.Press.top_off h).ne'
  exact (((he.mul hr.snd.fst).add hh).eventually_lt continuousAt_snd.snd.fst hg.1).and
    (((he.mul hr.snd.snd).add hh).eventually_lt continuousAt_snd.snd.snd hg.2)

def straight (d : Base) (z : Patch × ℝ) : Patch := (z.1.1,z.1.2+z.2 • d)
@[simp] theorem straight_start (d : Base) (z : Patch) : straight d (z,0)=z := by simp [straight]

def Next (d : Base) (u v : Patch) (t : ℝ) :=
  u.1=v.1 ∧ u.2.1=v.2.1+t*d.1 ∧ u.2.2.1≤v.2.2.1+t*d.2.1 ∧ u.2.2.2≤v.2.2.2+t*d.2.2

structure Track (p : Params) (F : Patch × ℝ→Patch) : Prop where
  start : ∀ z, F (z,0)=z
  cont : Continuous F
  shift : ∀ᶠ w in 𝓝 (code p,(0:ℝ)),∃ d,Gains (form (F w)) d ∧
    ∀ᶠ t in 𝓝[<] (0:ℝ),Next d (F (w.1,w.2+t)) (F w) t

theorem straight_track (h : Area p) (hd : Gains p d) : Track p (straight d) := by
  have hc : Continuous (straight d) := by unfold straight;fun_prop
  have hh := gain_near h hd
  rw [←straight_start d (code p)] at hh
  refine ⟨straight_start d,hc,?_⟩
  filter_upwards [(hc.continuousAt.prodMk continuousAt_const).eventually hh] with w hw
  refine ⟨d,hw,Eventually.of_forall fun t=>?_⟩
  simp [Next,straight,add_smul,add_assoc]

def drive (d : Base) (v : Patch) : Base :=
  (d.1,d.2.1,-(2*v.1.2*v.2.1+v.2.2.1)*d.1-v.2.1*d.2.1)
theorem drive_eq (hd : Tangent p d) : drive d (code p)=d := by
  exact Prod.ext rfl (Prod.ext rfl hd.symm)

theorem steer_track (h : Area p) (hd : Gains p d) (ht : Tangent p d) : Track p (steering d) := by
  have hc : Continuous (steering d) := continuous_iff_continuousAt.mpr fun z=>(forward_reg d z).continuousAt
  have hh := gain_near h hd
  let g := fun z=> (steering d z,drive d (steering d z))
  have hg : Continuous g := by unfold g drive;fun_prop
  have he : g (code p,0)=(code p,d) := by simp [g,steering,drive_eq ht]
  rw [←he] at hh
  refine ⟨start d,hc,?_⟩
  filter_upwards [hg.continuousAt.eventually hh] with w hw
  let z := steering d w
  let u := form z
  let b := drive d z
  have h' : Gains u b := hw
  obtain ⟨r,hr,hb⟩ := exists_between h'.2
  let k : Base := (b.1,b.2.1,r)
  refine ⟨k,⟨h'.1,hr⟩,?_⟩
  let Q := fun t:ℝ => b.2.2-t*d.1*(z.1.2*d.1+d.2.1)
  have hv : r<Q 0 := by simpa [Q] using hb
  have hQ : Continuous Q := by unfold Q;fun_prop
  filter_upwards [(hQ.continuousAt.eventually_mem (Ioi_mem_nhds hv)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hs ht
  have he : (steering d (w.1,w.2+t)).2.2.2=z.2.2.2+t*Q t := by
    simp only [Q,b,drive,z,steering,forward,form];ring
  refine ⟨rfl,?_,?_,?_⟩
  · simp only [k,b,drive,steering,forward,form];ring
  · simp only [k,b,drive,steering,forward,form];linarith
  rw [he];exact add_le_add_right (mul_le_mul_of_nonpos_left hs.le ht.le) _

end Chambers.Ascend.Basin.Vale
