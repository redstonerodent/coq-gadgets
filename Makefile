main:
	$(CMD) Gadgets.v
	$(CMD) Simulations.v
	$(CMD) ClosedClasses.v

CMD = coqc -R ~/Documents/classes/6.822/frap Frap

clean:
	rm -f *.vo *.glob *.aux .lia.cache .nia.cache *.vok *.vos .*.aux
