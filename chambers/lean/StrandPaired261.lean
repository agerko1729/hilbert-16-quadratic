import StrandBand261

/-! Each launch strictly between the two
    branches has finite exits in both
    time directions. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine
namespace Fan
open March (Strip go)
variable {u v:Site} {x:Plane} {κ N y:ℝ} (b:Fan u)
variable {l:ℝ}
def slot (v:Site) (l:ℝ):Set Plane:={x | x.2∈Ioo l v.2.2 ∧ x.1∈Ioo (b.left (v,x.2)) (b.right (v,x.2))}
def send (κ N:ℝ) (v:Site) (l:ℝ):March.Strip:=
  ⟨fun z=>b.d (v,z),fun z=>b.e (v,z),fun z=>b.a (v,z),fun z=>b.g (v,z),l,v.2.2,κ,N⟩
def pull (κ N:ℝ) (v:Site) (l:ℝ):March.Strip:=
  ⟨fun z=>b.e (v,z),fun z=>b.d (v,z),fun z=> -b.g (v,z),fun z=> -b.a (v,z),l,v.2.2,κ,N⟩
theorem sends (hx:x∈b.slot v l):x∈(b.send κ N v l).inside:=
  ⟨hx.1,sub_pos.mpr hx.2.1,sub_pos.mpr hx.2.2⟩
theorem pulls (hx:x∈b.slot v l):x∈(b.pull κ N v l).inside:=
  ⟨hx.1,sub_pos.mpr hx.2.2,sub_pos.mpr hx.2.1⟩
variable {b}
namespace Band
variable (h:b.Band κ N v l)
include h
theorem ranges (hy:x.2∈Icc l v.2.2) (hd:0≤b.d (v,x)) (he:0≤b.e (v,x)):b.Limits κ N (v,x):=
  (h.all _ hy).bounds _ ⟨sub_nonneg.mp hd,sub_nonneg.mp he⟩
theorem smooth (hy:x.2∈Icc l v.2.2):
    ContinuousAt (fun x=>b.d (v,x)) x ∧ ContinuousAt (fun x=>b.e (v,x)) x:=by
  have he:ContinuousAt (fun x:Plane=>(v,x.2)) x:=continuousAt_const.prodMk continuousAt_snd
  have hl:=(h.all _ hy).left.continuousAt.comp (f:=fun x:Plane=>(v,x.2)) (x:=x) he
  have hr:=(h.all _ hy).right.continuousAt.comp (f:=fun x:Plane=>(v,x.2)) (x:=x) he
  exact ⟨continuousAt_fst.sub hl,hr.sub continuousAt_fst⟩
theorem coincide (hy:x.2=v.2.2):b.d (v,x)+b.e (v,x)=0:=by
  unfold d e;dsimp only;rw [hy,h.center.1,h.center.2];ring
theorem rates {t j:ℝ} {z:ℝ→Plane} (hy:(z t).2∈Icc l v.2.2)
    (hd:HasDerivAt z ((j*March.rate (z t)) • vel v.1 (z t)) t):
    HasDerivAt (fun s=>b.d (v,z s)) ((j*b.a (v,z t))*b.d (v,z t)) t ∧
    HasDerivAt (fun s=>b.e (v,z s)) ((j*b.g (v,z t))*b.e (v,z t)) t:=by
  have hu:=h.all _ hy
  have hf:=b.r.scaled_rate (hu.forward (z t) rfl).1 hd
  have hk:HasDerivAt z ((-(j*March.rate (z t))) • vel (flip v).1 (z t)) t:=by
    simpa only [flip,Node.neg_vel,neg_smul,smul_neg,neg_neg] using hd
  have hr:=(b.l.scaled_rate (hu.backward (z t) rfl).1 hk).neg
  constructor
  · have hh:j*b.a (v,z t)=j*March.rate (z t)*b.r.scale (v,z t):=by unfold a;ring
    rw [hh];exact hf
  have he(x:Plane):b.e (v,x)= -b.l.gap (flip v,x):=by
    change _-_= -(_-_);rw [neg_sub];rfl
  simp only [he,g,mul_neg,mul_assoc,neg_mul,neg_neg] at hr ⊢
  exact hr

theorem forward:(b.send κ N v l).Sound v.1:=by
  refine ⟨h.pos,fun _ hy=>h.smooth hy,?_,?_,?_⟩
  · intro x hx hy
    have hh:=h.coincide hy
    have he:0≤b.d (v,x) ∧ 0≤b.e (v,x):=hx.2
    change b.d (v,x)=0
    linarith only [he.1,he.2,hh]
  · intro x hx
    obtain ⟨ha,hg,hl,_,_,he⟩:=h.ranges hx.1 hx.2.1 hx.2.2
    change _ ∧ _ ∧ b.a (v,x)≤0 ∧ κ≤b.g (v,x)
    exact ⟨he,hl,by linarith only [ha,h.pos],by linarith only [ha,h.pos,hg]⟩
  intro x t hx
  have hd:=h.rates (j:=1) hx.1 (by rw [one_mul];exact March.ode ..)
  simp only [one_mul] at hd
  exact hd
theorem backward:(b.pull κ N v l).Sound (-v.1):=by
  refine ⟨h.pos,fun _ hy=>(h.smooth hy).symm,?_,?_,?_⟩
  · intro x hx hy
    have hh:=h.coincide hy
    have he:0≤b.e (v,x) ∧ 0≤b.d (v,x):=hx.2
    change b.e (v,x)=0
    linarith only [he.1,he.2,hh]
  · intro x hx
    obtain ⟨ha,hg,_,hl,he,_⟩:=h.ranges hx.1 hx.2.2 hx.2.1
    change _ ∧ _ ∧ -b.g (v,x)≤0 ∧ κ≤ -b.a (v,x)
    exact ⟨he,neg_le_neg hl,by linarith only [ha,h.pos,hg],ha⟩
  intro x t hx
  have hd:=h.rates (j:= -1) hx.1 (by
    simpa only [neg_one_mul,neg_smul,Node.neg_vel,smul_neg] using March.ode (-v.1) x t)
  simp only [neg_one_mul] at hd
  exact hd.symm
end Band
end Fan
end Chambers.Strand